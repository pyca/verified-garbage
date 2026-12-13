module

public import VerifiedGarbage.Impl.AesGcm.X86_64.BlocksTo
public import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Stitch
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Contract
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Piece
public import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Call
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.Framework.WriteBytes
public import VerifiedGarbage.Proof.Framework.X86_64.Frame
public import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract
public import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecTo
public import VerifiedGarbage.Spec.Aes
public import VerifiedGarbage.Spec.Gcm.OutOfPlace
import VerifiedGarbage.Proof.Aes.KeyExp
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Full
import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksVerifiedP
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
import VerifiedGarbage.Proof.AesGcm.X86_64.Mask
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Cmac.Stream
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.TaintBatch
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Gcm.Be64
import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.Gcm.Split
import VerifiedGarbage.Proof.Gcm.Stream
meta import VerifiedGarbage.Impl.AesGcm.X86_64
meta import VerifiedGarbage.Impl.AesGcm.X86_64.BlocksTo
meta import VerifiedGarbage.Impl.Gcm.X86_64
meta import VerifiedGarbage.Impl.Gcm.X86_64.Pclmul
meta import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
meta import VerifiedGarbage.Proof.Aes.X86_64.Lit
meta import VerifiedGarbage.Proof.Aes.X86_64.Vaes.Rounds
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Full
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Stitch
meta import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Piece
meta import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksVerified
meta import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Cmp
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Env
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
meta import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Mask
meta import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Call
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Run
meta import VerifiedGarbage.Proof.Cmac.Frame
meta import VerifiedGarbage.Proof.Cmac.Spec
meta import VerifiedGarbage.Proof.Cmac.Stream
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.RegSetOrder
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.Framework.WriteBytes
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Frame
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Masked
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Gcm.Be64
meta import VerifiedGarbage.Proof.Gcm.Bits
meta import VerifiedGarbage.Proof.Gcm.Ctr
meta import VerifiedGarbage.Proof.Gcm.Spec
meta import VerifiedGarbage.Proof.Gcm.Split
meta import VerifiedGarbage.Proof.Gcm.Stream
meta import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecTo
meta import VerifiedGarbage.Spec.Aes
meta import VerifiedGarbage.TCB.X86_64.Isa
meta import VerifiedGarbage.TCB.X86_64.State

/-! ### `AesGcm.X86_64.BlocksTo.Base`, which only this module used -/

section

/-!
# AES-GCM on whole blocks out of place, x86-64: the setting

Untrusted: everything here is checked by Lean. The arguments of the entry
state `s` (`K`, `C`, `Y`, `Src`, `n`, `Dst`, `S`), their regions, and the
facts of `blocksToPreM` by name (`BT`); the entry, which keeps the arguments
in `scratch` (`entry_ok`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.BlocksTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.BlocksTo
open VG.Impl.AesGcm.X86_64.Blocks (argCtx argRounds argCtr argY argN)
open VG.Spec.Gcm (Block blockAt blocksAt)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

section
variable (s : State)

abbrev K : Addr := s.gpr .rdi
abbrev C : Addr := s.gpr .rdx
abbrev Y : Addr := s.gpr .rcx
abbrev Src : Addr := s.gpr .r8
abbrev n : Nat := (s.gpr .r9).toNat
abbrev Dst (compact : Bool := false) : Addr := if compact then s.gpr .r10 else stackArg s 0
abbrev S (compact : Bool := false) : Addr := stackArg s (if compact then 0 else 2)
abbrev SP : Addr := s.gpr .rsp
abbrev cR : Region := ⟨C s, 16⟩
abbrev yR : Region := ⟨Y s, 16⟩
abbrev srcR : Region := ⟨Src s, n s * 16⟩
abbrev dR (compact : Bool := false) : Region := ⟨Dst s compact, n s * 16⟩
abbrev sR (compact : Bool := false) : Region := ⟨S s compact, 2112⟩
/-- The stack arguments `dst`, `dst_n` and `scratch`. -/
abbrev argCount (compact : Bool) : Nat := if compact then 1 else 3
abbrev aR (compact : Bool := false) : Region := ⟨SP s + BitVec.ofNat 64 8, 8 * argCount compact⟩
/-- What the code writes: the counter, `Y`, the output and `scratch`. -/
abbrev wR (compact : Bool := false) : List Region := [cR s, yR s, dR s compact, sR s compact]
/-- The stack the calls use. -/
abbrev callBytes (compact : Bool) : Nat := if compact then 8 else 24
abbrev tR (compact : Bool := false) : Region := below (SP s) (callBytes compact)

end

/-- The key context, of kind `M`. -/
abbrev kR (M : CtxMode) (s : State) : Region := ⟨K s, M.len⟩

/-- `blocksToPreM M`, by name (with the output's length `dst_n` replaced by
`n`, which it equals). -/
structure BT (M : CtxMode) (s : State) (aliasOK : Bool := false) (compact : Bool := false) : Prop where
  rd : s.rd = [kR M s, srcR s, aR s compact]
  wr : s.wr = wR s compact
  dn : if compact then True else stackArg s 1 = s.gpr .r9
  k_c : (kR M s).Disjoint (cR s)
  k_y : (kR M s).Disjoint (yR s)
  k_d : (kR M s).Disjoint (dR s compact)
  k_s : (kR M s).Disjoint (sR s compact)
  c_y : (cR s).Disjoint (yR s)
  c_r : (cR s).Disjoint (srcR s)
  c_d : (cR s).Disjoint (dR s compact)
  c_s : (cR s).Disjoint (sR s compact)
  c_a : (cR s).Disjoint (aR s compact)
  y_r : (yR s).Disjoint (srcR s)
  y_d : (yR s).Disjoint (dR s compact)
  y_s : (yR s).Disjoint (sR s compact)
  y_a : (yR s).Disjoint (aR s compact)
  r_d : if aliasOK then Src s = Dst s compact ∨ (srcR s).Disjoint (dR s compact) else (srcR s).Disjoint (dR s compact)
  r_s : (srcR s).Disjoint (sR s compact)
  d_s : (dR s compact).Disjoint (sR s compact)
  d_a : (dR s compact).Disjoint (aR s compact)
  s_a : (sR s compact).Disjoint (aR s compact)
  t_c : (⟨SP s, 8⟩ : Region).Disjoint (cR s)
  t_y : (⟨SP s, 8⟩ : Region).Disjoint (yR s)
  t_d : (⟨SP s, 8⟩ : Region).Disjoint (dR s compact)
  t_s : (⟨SP s, 8⟩ : Region).Disjoint (sR s compact)
  b_k : (tR s compact).Disjoint (kR M s)
  b_c : (tR s compact).Disjoint (cR s)
  b_y : (tR s compact).Disjoint (yR s)
  b_r : (tR s compact).Disjoint (srcR s)
  b_d : (tR s compact).Disjoint (dR s compact)
  b_s : (tR s compact).Disjoint (sR s compact)
  w_k : (K s).toNat + M.len ≤ 2 ^ 64
  w_c : (C s).toNat + 16 ≤ 2 ^ 64
  w_y : (Y s).toNat + 16 ≤ 2 ^ 64
  w_r : (Src s).toNat + n s * 16 ≤ 2 ^ 64
  w_d : (Dst s compact).toNat + n s * 16 ≤ 2 ^ 64
  w_s : (S s compact).toNat + 2112 ≤ 2 ^ 64
  w_t : if compact then True else 24 ≤ (SP s).toNat
  w_sp : (SP s).toNat + 8 * (argCount compact + 1) ≤ 2 ^ 64
  rounds : (s.gpr .rsi).toNat = 10 ∨ (s.gpr .rsi).toNat = 12 ∨ (s.gpr .rsi).toNat = 14
  ok : M.ok s.mem (K s)

theorem BT.layout {M : CtxMode} {s : State} {aliasOK compact : Bool} (hp : BT M s aliasOK compact) :
    Src s = Dst s compact ∨ (srcR s).Disjoint (dR s compact) := by
  cases aliasOK
  · exact Or.inr hp.r_d
  · exact hp.r_d

theorem BT.ofM {M : CtxMode} {s : State} (h : Proof.AesGcm.blocksToPreM M s) : BT M s := by
  simp only [Proof.AesGcm.blocksToPreM, Proof.AesGcm.args, Proof.AesGcm.arg, Proof.AesGcm.ret,
    Proof.AesGcm.stk24, Proof.AesGcm.rounds] at h
  obtain hA : stackArgAddr s 0 = s.gpr .rsp + BitVec.ofNat 64 8 := by simp [stackArgAddr]
  sig_split h
  rename_i a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ a₁₉ a₂₀ a₂₁ a₂₂ a₂₃ a₂₄ a₂₅ a₂₆ a₂₇
    a₂₈ a₂₉ a₃₀ a₃₁ a₃₂ a₃₃ a₃₄ a₃₅ a₃₆ a₃₇ a₃₈ a₃₉ a₄₀
  have a₄₁ := h
  clear h
  rw [hA] at a₁ a₁₂ a₁₆ a₂₀ a₂₁
  rw [a₃] at a₂ a₆ a₁₀ a₁₄ a₁₇ a₁₉ a₂₀ a₂₄ a₃₀ a₃₆
  exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈, a₁₉, a₂₀, a₂₁, a₂₂,
    a₂₃, a₂₄, a₂₅, a₂₆, a₂₇, a₂₈, a₂₉, a₃₀, a₃₁, a₃₂, a₃₃, a₃₄, a₃₅, a₃₆, a₃₇, a₃₈, a₃₉, a₄₀, a₄₁⟩

/-! ## The arguments kept -/

/-- The arguments kept in `scratch` at `S`: the plaintext, the number of
blocks and the output of what is left after `q` blocks. -/
structure Kept (s : State) (q : Nat) (m : Mem) (compact : Bool := false) : Prop where
  ctx : m.readW (S s compact) 64 = K s
  rounds : m.readW (S s compact + BitVec.ofNat 64 8) 64 = s.gpr .rsi
  ctr : m.readW (S s compact + BitVec.ofNat 64 16) 64 = C s
  y : m.readW (S s compact + BitVec.ofNat 64 24) 64 = Y s
  src : m.readW (S s compact + BitVec.ofNat 64 32) 64 = Src s + BitVec.ofNat 64 (16 * q)
  n : m.readW (S s compact + BitVec.ofNat 64 40) 64 = BitVec.ofNat 64 (n s - q)
  dst : m.readW (S s compact + BitVec.ofNat 64 48) 64 = Dst s compact + BitVec.ofNat 64 (16 * q)

/-- The slots of the arguments kept. -/
abbrev kR' (s : State) (compact : Bool := false) : Region := ⟨S s compact, 56⟩

section
variable {M : CtxMode} {s : State} {aliasOK compact : Bool} (hp : BT M s aliasOK compact)
include hp

theorem s_in {d k : Nat} (h : d + k ≤ 2112) : InRegions s.wr (S s compact + BitVec.ofNat 64 d) k :=
  in_off (rs := s.wr) (by rw [hp.wr]; exact covers_of_mem (by simp)) h (by decide)

theorem s_in' {d k : Nat} (h : d + k ≤ 2112) : InRegions (s.rd ++ s.wr) (S s compact + BitVec.ofNat 64 d) k :=
  in_left (s_in hp h)

/-- The stack argument `i` (of three) is readable. -/
theorem a_in {i : Nat} (hi : i < argCount compact) : InRegions (s.rd ++ s.wr) (SP s + BitVec.ofNat 64 (8 * (i + 1))) 8 :=
  ⟨aR s compact, by rw [hp.rd]; simp, Offset.contains _ (by omega_using []) (by omega_using [hi]) (by have := hp.w_sp; cases compact <;> simp_all only [argCount, Bool.false_eq_true, ↓reduceIte] <;> omega_arith)⟩

omit hp in
/-- The slots of the arguments are in `scratch`, apart from the powers. -/
theorem kR'_sub : (kR' s compact).Sub (sR s compact) := Region.sub_prefix (by decide)

/-- What a frame of the regions written keeps: the stack arguments. -/
theorem keep_a {m m' : Mem} (hf : Frame (wR s compact) m m') {i : Nat} (hi : i < argCount compact) :
    m'.readW (SP s + BitVec.ofNat 64 (8 * (i + 1))) 64 = m.readW (SP s + BitVec.ofNat 64 (8 * (i + 1))) 64 :=
  hf.readW (r := ⟨SP s + BitVec.ofNat 64 (8 * (i + 1)), 8⟩) (Region.contains_self _ _) (fun r hr => by
    obtain hs : Region.Sub ⟨SP s + BitVec.ofNat 64 (8 * (i + 1)), 8⟩ (aR s compact) := by
      obtain e : SP s + BitVec.ofNat 64 (8 * (i + 1)) = SP s + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega_using []
      rw [e]; exact Offset.sub_base _ (by omega_using [hi])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hp.c_a.symm.sub_left hs
    · exact hp.y_a.symm.sub_left hs
    · exact hp.d_a.symm.sub_left hs
    · exact hp.s_a.symm.sub_left hs) (by decide)

/-- The return address, through a frame of the regions written. -/
theorem keep_r {m m' : Mem} (hf : Frame (wR s compact) m m') : m'.readW (SP s) 64 = m.readW (SP s) 64 :=
  hf.readW (r := ⟨SP s, 8⟩) (Region.contains_self _ _) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hp.t_c
    · exact hp.t_y
    · exact hp.t_d
    · exact hp.t_s) (by decide)

end

section
variable {M : CtxMode} {s : State} {aliasOK compact : Bool} (hp : BT M s aliasOK compact)
include hp

theorem pointers_ok : WP isa (.block (pointers compact)) s fun t =>
    t.gpr .r11 = S s compact ∧ t.gpr .r10 = Dst s compact ∧
    (∀ r, r ≠ .r11 → r ≠ .r10 → t.gpr r = s.gpr r) ∧
    t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  cases compact
  ·
    have src := a_in hp (i := 2) (by decide)
    have dst := a_in hp (i := 0) (by decide)
    apply WP.of_runBlock
    refine ⟨(s.setReg .r11 (S s false)).setReg .r10 (Dst s false), by xrun [pointers, src, dst], ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp [S, stackArg, stackArgAddr, gpr_setReg]
    · simp [Dst, stackArg, stackArgAddr, gpr_setReg]
    · intro r a b; simp [gpr_setReg, a, b]

  · have scr := a_in hp (i := 0) (by decide)
    apply WP.of_runBlock
    refine ⟨s.setReg .r11 (S s true), by xrun [pointers, scr], ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp [S, stackArg, stackArgAddr, gpr_setReg]
    · simp [Dst, gpr_setReg]
    · intro r hr _; simp [gpr_setReg, hr]

/-- The entry: the arguments kept, with `scratch` in `r11` and `dst` in `r10`. -/
theorem entry_ok : WP isa (.block (entry compact)) s fun s₁ => s₁.gpr .r11 = S s compact ∧
    s₁.gpr .r10 = Dst s compact ∧ (∀ r, r ≠ .r11 → r ≠ .r10 → s₁.gpr r = s.gpr r) ∧
    Kept s 0 s₁.mem compact ∧ Frame [kR' s compact] s.mem s₁.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
  have w₁ := s_in hp (show 0 + 8 ≤ 2112 by decide)
  have w₂ := s_in hp (show 8 + 8 ≤ 2112 by decide)
  have w₃ := s_in hp (show 16 + 8 ≤ 2112 by decide)
  have w₄ := s_in hp (show 24 + 8 ≤ 2112 by decide)
  have w₅ := s_in hp (show 32 + 8 ≤ 2112 by decide)
  have w₆ := s_in hp (show 40 + 8 ≤ 2112 by decide)
  have w₇ := s_in hp (show 48 + 8 ≤ 2112 by decide)
  have sep : ∀ a d : Nat, a + 8 ≤ d ∨ d + 8 ≤ a → a + 8 ≤ 2112 → d + 8 ≤ 2112 →
      Mem.Sep (S s compact + BitVec.ofNat 64 a) (64 / 8) (S s compact + BitVec.ofNat 64 d) (64 / 8) :=
    fun a d h ha hd => Offset.sep _ h (by omega_using [ha]) (by omega_using [hd])
  have s₁₂ := sep 0 8 (by decide) (by decide) (by decide)
  have s₁₃ := sep 0 16 (by decide) (by decide) (by decide)
  have s₁₄ := sep 0 24 (by decide) (by decide) (by decide)
  have s₁₅ := sep 0 32 (by decide) (by decide) (by decide)
  have s₁₆ := sep 0 40 (by decide) (by decide) (by decide)
  have s₁₇ := sep 0 48 (by decide) (by decide) (by decide)
  simp only [BitVec.add_zero] at s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇
  have s₂₃ := sep 8 16 (by decide) (by decide) (by decide)
  have s₂₄ := sep 8 24 (by decide) (by decide) (by decide)
  have s₂₅ := sep 8 32 (by decide) (by decide) (by decide)
  have s₂₆ := sep 8 40 (by decide) (by decide) (by decide)
  have s₂₇ := sep 8 48 (by decide) (by decide) (by decide)
  have s₃₄ := sep 16 24 (by decide) (by decide) (by decide)
  have s₃₅ := sep 16 32 (by decide) (by decide) (by decide)
  have s₃₆ := sep 16 40 (by decide) (by decide) (by decide)
  have s₃₇ := sep 16 48 (by decide) (by decide) (by decide)
  have s₄₅ := sep 24 32 (by decide) (by decide) (by decide)
  have s₄₆ := sep 24 40 (by decide) (by decide) (by decide)
  have s₄₇ := sep 24 48 (by decide) (by decide) (by decide)
  have s₅₆ := sep 32 40 (by decide) (by decide) (by decide)
  have s₅₇ := sep 32 48 (by decide) (by decide) (by decide)
  have s₆₇ := sep 40 48 (by decide) (by decide) (by decide)
  have hn : BitVec.ofNat 64 (n s - 0) = s.gpr .r9 := by simp
  unfold entry
  rw [WP.block_append_iff]
  refine WP.mono (pointers_ok hp) fun t ⟨scr, dst, regs, mem, rd, wr⟩ => ?_
  have ctx := regs .rdi (by decide) (by decide)
  have rounds := regs .rsi (by decide) (by decide)
  have ctr := regs .rdx (by decide) (by decide)
  have y := regs .rcx (by decide) (by decide)
  have src := regs .r8 (by decide) (by decide)
  have count := regs .r9 (by decide) (by decide)
  apply WP.of_runBlock
  refine ⟨_, by
    simp only [argCtx, argRounds, argCtr, argY, argSrc, argN, argDst]
    xrun [scr, dst, wr, w₁, w₂, w₃, w₄, w₅, w₆, w₇],
    ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact scr
  · exact dst
  · exact regs
  all_goals try simp (disch := first | decide | with_reducible assumption) only [gpr_setReg, ite_true, reduceCtorEq, ↓reduceIte,
    Mem.readW_writeW_self64, Mem.readW_writeW_sep, Nat.mul_zero, BitVec.add_zero, hn, mem, ctx, rounds, ctr, y, src, count, scr, dst]
  · have c : ∀ d, d + 8 ≤ 56 → (kR' s compact).Contains (S s compact + BitVec.ofNat 64 d) (64 / 8) :=
      fun d h₂ => Offset.contains_base _ h₂ (by omega_using [h₂])
    have c0 : (kR' s compact).Contains (S s compact) (64 / 8) := by simpa using c 0 (by decide)
    exact (((((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ c0).writeW
      (List.mem_singleton_self _) _ (c 8 (by decide))).writeW
      (List.mem_singleton_self _) _ (c 16 (by decide))).writeW
      (List.mem_singleton_self _) _ (c 24 (by decide))).writeW
      (List.mem_singleton_self _) _ (c 32 (by decide))).writeW
      (List.mem_singleton_self _) _ (c 40 (by decide))).writeW
      (List.mem_singleton_self _) _ (c 48 (by decide))
  · exact rd

end

end VG.Proof.AesGcm.X86_64.BlocksTo

end

end

/-!
# AES-GCM on whole blocks out of place, x86-64: after the first blocks

Untrusted: everything here is checked by Lean. `Mid s q k` holds once the
first `q` blocks of the plaintext are encrypted into the output and hashed,
with the arguments kept for the rest after `k` blocks: after the entry
(`mid_entry`, with `q = k = 0`), and after `rest` (`rest_ok`, `k = q`). The
plaintext is never written: every region written is apart from it
(`src_wR`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.BlocksTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.BlocksTo
open VG.Impl.AesGcm.X86_64.Blocks (argCtx argRounds argCtr argY argN)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)

section
variable (s : State)

abbrev R : Nat := (s.gpr .rsi).toNat
abbrev ciph : Block → Block := ctxCiph s.mem (K s) (R s)
abbrev cb : Block := blockAt s.mem (C s)
abbrev hk : Block := ctxH s.mem (K s)
abbrev y₀ : Block := blockAt s.mem (Y s)
/-- Where the plaintext and the output left after `q` blocks start. -/
abbrev sq (q : Nat) : Addr := Src s + BitVec.ofNat 64 (16 * q)
abbrev dq (q : Nat) : Addr := Dst s + BitVec.ofNat 64 (16 * q)
/-- The ciphertext of the first `q` blocks. -/
abbrev ct (q : Nat) : List Block := ctr32 (ciph s) (cb s) (blocksAt s.mem (Src s) q)

end

/-- The first `q` blocks encrypted into the output and hashed, the arguments
kept for what is left after `k` blocks. -/
structure Mid (s : State) (q k : Nat) (st : State) (compact : Bool := false) : Prop where
  q_le : q ≤ n s
  rsp : st.gpr .rsp = SP s
  saved : ∀ r ∈ calleeSaved, st.gpr r = s.gpr r
  rd : st.rd = s.rd
  wr : st.wr = s.wr
  kept : Kept s k st.mem compact
  frame : Frame (wR s compact) s.mem st.mem
  /-- Before the first ciphertext store the short CTR path can still read all its input. -/
  src0 : q = 0 → blocksAt st.mem (Src s) (n s) = blocksAt s.mem (Src s) (n s)
  data : blocksAt st.mem (Dst s compact) q = ct s q
  ctr : blockAt st.mem (C s) = Nat.repeat inc32 q (cb s)
  y : blockAt st.mem (Y s) = ghashFrom (hk s) (y₀ s) (ct s q)

section
variable {M : CtxMode} {s : State} {aliasOK compact : Bool} (hp : BT M s aliasOK compact)
include hp

/-- The slots of the arguments are apart from the other regions written. -/
theorem kR'_disj : ∀ r ∈ [cR s, yR s, dR s compact], (kR' s compact).Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (hp.c_s.sub_right (kR'_sub (s := s) (compact := compact))).symm
  · exact (hp.y_s.sub_right (kR'_sub (s := s) (compact := compact))).symm
  · exact (hp.d_s.sub_right (kR'_sub (s := s) (compact := compact))).symm

omit hp in
/-- The plaintext is apart from everything written for disjoint buffers. -/
theorem src_wR (hp : BT M s false compact) : ∀ r ∈ wR s compact, (srcR s).Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  exacts [hp.c_r.symm, hp.y_r.symm, hp.r_d, hp.r_s]

/-- The key schedule, through a frame of the regions written. -/
theorem keep_sch {m m' : Mem} (hf : Frame (wR s compact) m m') :
    Spec.Aes.bytesAt m' (K s) (16 * (R s + 1)) = Spec.Aes.bytesAt m (K s) (16 * (R s + 1)) := by
  obtain hRb : 16 * (R s + 1) ≤ 256 := by rcases hp.rounds with h | h | h <;> simp only [R, h] <;> decide
  exact bytesAt_frame hf (fun r hr => by
    obtain hs : Region.Sub ⟨K s, 16 * (R s + 1)⟩ (kR M s) := Region.sub_prefix (Nat.le_trans hRb M.ge)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hp.k_c.sub_left hs
    · exact hp.k_y.sub_left hs
    · exact hp.k_d.sub_left hs
    · exact hp.k_s.sub_left hs) (by have := hp.w_k; have := M.ge; omega_arith)

/-- The hash subkey, through a frame of the regions written. -/
theorem keep_h {m m' : Mem} (hf : Frame (wR s compact) m m') :
    blockAt m' (K s + BitVec.ofNat 64 240) = blockAt m (K s + BitVec.ofNat 64 240) :=
  blockAt_frame hf (fun r hr => by
    obtain hs : Region.Sub ⟨K s + BitVec.ofNat 64 240, 16⟩ (kR M s) := Offset.sub_base _ (by have := M.ge; omega_arith)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hp.k_c.sub_left hs
    · exact hp.k_y.sub_left hs
    · exact hp.k_d.sub_left hs
    · exact hp.k_s.sub_left hs)

omit hp in
theorem Kept.frame {k : Nat} {m m' : Mem} (h : Kept s k m compact) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (kR' s compact).Disjoint r) : Kept s k m' compact := by
  obtain e : ∀ d, d + 8 ≤ 56 → m'.readW (S s compact + BitVec.ofNat 64 d) 64 = m.readW (S s compact + BitVec.ofNat 64 d) 64 :=
    fun d h₁ => hf.readW (Offset.contains_base _ h₁ (by omega_arith)) hd (by decide)
  obtain e0 : m'.readW (S s compact) 64 = m.readW (S s compact) 64 := by simpa using e 0 (by decide)
  exact ⟨by rw [e0]; exact h.ctx, by rw [e 8 (by decide)]; exact h.rounds,
    by rw [e 16 (by decide)]; exact h.ctr, by rw [e 24 (by decide)]; exact h.y,
    by rw [e 32 (by decide)]; exact h.src, by rw [e 40 (by decide)]; exact h.n,
    by rw [e 48 (by decide)]; exact h.dst⟩

omit hp in
/-- A frame of `scratch`'s slots keeps a block apart from them. -/
theorem block_kR' {m m' : Mem} (hf : Frame [kR' s compact] m m') {p : Addr} (hd : (⟨p, 16⟩ : Region).Disjoint (kR' s compact)) :
    blockAt m' p = blockAt m p :=
  blockAt_frame hf fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd

omit hp in
theorem frame_kR' {m m' : Mem} (hf : Frame [kR' s compact] m m') : Frame (wR s compact) m m' :=
  hf.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨sR s compact, by simp, kR'_sub⟩

theorem source_kept {m m' : Mem} (hf : Frame [kR' s compact] m m') :
    blocksAt m' (Src s) (n s) = blocksAt m (Src s) (n s) :=
  blocksAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    rw [Nat.mul_comm]; exact hp.r_s.sub_right kR'_sub) (by have := hp.w_r; omega_arith)

theorem mid_entry {s₁ : State} (hsp : s₁.gpr .rsp = s.gpr .rsp)
    (hcs : ∀ r ∈ calleeSaved, s₁.gpr r = s.gpr r)
    (hk : Kept s 0 s₁.mem compact) (hf : Frame [kR' s compact] s.mem s₁.mem) (hrd : s₁.rd = s.rd) (hwr : s₁.wr = s.wr) :
    Mid s 0 0 s₁ compact :=
  ⟨Nat.zero_le _, hsp, hcs, hrd, hwr, hk, frame_kR' hf, fun _ => source_kept hp hf, rfl,
    block_kR' hf (kR'_disj hp _ (by simp)).symm, block_kR' hf (kR'_disj hp _ (by simp)).symm⟩

/-- `Mid` through a frame of `scratch`'s slots that keeps the stack pointer
and the callee-saved registers. -/
theorem Mid.slots {q k k' : Nat} {st st' : State} (h : Mid s q k st compact)
    (hsp : st'.gpr .rsp = st.gpr .rsp) (hcs : ∀ r ∈ calleeSaved, st'.gpr r = st.gpr r) (hk : Kept s k' st'.mem compact)
    (hf : Frame [kR' s compact] st.mem st'.mem) (hrd : st'.rd = st.rd) (hwr : st'.wr = st.wr) : Mid s q k' st' compact := by
  refine ⟨h.q_le, by rw [hsp, h.rsp], fun r hr => by rw [hcs r hr, h.saved r hr], hrd.trans h.rd,
    hwr.trans h.wr, hk, h.frame.trans (frame_kR' hf), fun e => (source_kept hp hf).trans (h.src0 e), ?_, ?_, ?_⟩
  · rw [← h.data]
    exact blocksAt_frame hf (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [Nat.mul_comm]
      exact (kR'_disj hp (dR s compact) (by simp)).symm.sub_left (Region.sub_prefix (by have := h.q_le; omega_arith)))
      (by have := hp.w_d; have := h.q_le; omega_arith)
  · rw [← h.ctr]; exact block_kR' hf (kR'_disj hp _ (by simp)).symm
  · rw [← h.y]; exact block_kR' hf (kR'_disj hp _ (by simp)).symm

end

end VG.Proof.AesGcm.X86_64.BlocksTo

end

/-! ### `AesGcm.X86_64.BlocksTo.Stitch`, which this module and modules that import it used -/

section

/-!
# AES-GCM on whole blocks out of place, x86-64: the first `16 ⌊n / 16⌋` blocks in one pass

Untrusted: everything here is checked by Lean. After the entry, if there are
at least 16 blocks, `r9` becomes `16 ⌊n / 16⌋` and `r11` the working space
(`split_ok`), which with the output in `r10` and the other arguments still in
their registers meets what the out-of-place interleaved loops need
(`spreTo_of`). The comparison of the count of blocks with 16
(`cmp16_ok`), or with the minimum the loops need (`cmpMinimum_ok`), sets
`CF` if there are fewer.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.BlocksTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.BlocksTo
open VG.Proof.Gcm.X86_64.Stitch (CtxMode SPreTo EPostTo StitchToOkM)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)

/-- The registers the entry leaves as they were. -/
def argRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]

theorem contains_prefix (a : Addr) {k L : Nat} (h : k ≤ L) : (⟨a, L⟩ : Region).Contains a k := by
  simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; exact h

section
variable {aligned : Bool} {M : CtxMode} {s : State} (hp : BT M s)
include hp

/-- `r9 := 16 ⌊r9 / 16⌋` and `r11` at the powers. -/
theorem split_ok {s₁ : State} (h9 : s₁.gpr .r9 = s.gpr .r9) (h11 : s₁.gpr .r11 = S s) :
    WP isa (.block (([.mov .rax (.reg .r9), .alu .and .rax (imm 15), .alu .sub .r9 (.reg .rax)] : List Instr) ++
      Blocks.scratchSetup aligned)) s₁ fun s₃ =>
      s₃.gpr .r9 = BitVec.ofNat 64 (n s - n s % 16) ∧ s₃.gpr .r11 = S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s)) ∧
      (∀ r, r ≠ .rax → r ≠ .r9 → r ≠ .r11 → s₃.gpr r = s₁.gpr r) ∧
      s₃.mem = s₁.mem ∧ s₃.rd = s₁.rd ∧ s₃.wr = s₁.wr := by
  exact WP.mono (Blocks.split_ok (aligned := aligned) (s := s) h9) fun st ⟨a, b, c, d, e, f⟩ =>
    ⟨a, by rw [b, h11]; exact AlignedScratch.ptr_eq aligned (S s) hp.w_s, c, d, e, f⟩

omit hp in
/-- What the out-of-place loops need, from the arguments in their
registers, `r9 = 16 ⌊n / 16⌋`, the output in `r10` and the working space in
`r11`. -/
theorem spreTo_of {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {q lo : Nat} {s₃ : State} (hq16 : lo ≤ q) (hqle : q ≤ n s) (h9 : s₃.gpr .r9 = BitVec.ofNat 64 q)
    (hg : ∀ r ∈ argRegs, s₃.gpr r = s.gpr r) (h10 : s₃.gpr .r10 = Dst s compact)
    (h11 : s₃.gpr .r11 = S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact))) (hrd : s₃.rd = s.rd)
    (hwr : s₃.wr = s.wr) (hf₃ : Frame [kR' s compact] s.mem s₃.mem) : SPreTo M s₃ lo := by
  obtain hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
  obtain hq : (s₃.gpr .r9).toNat = q := by rw [h9, toNat_ofNat_of_lt (by omega_using [hqle, hn])]
  obtain hqn : 16 * q ≤ n s * 16 := by omega_using [hqle]
  obtain pd : Region.Sub ⟨Dst s compact, 16 * q⟩ (dR s compact) := Region.sub_prefix hqn
  obtain pr : Region.Sub ⟨Src s, 16 * q⟩ (srcR s) := Region.sub_prefix hqn
  obtain ps : Region.Sub ⟨S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact)), 1024⟩ (sR s compact) := Offset.sub_base _ (by have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [this])
  have hws := hp.w_s
  obtain ts : (S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact))).toNat = (S s compact).toNat + AlignedScratch.offset aligned (S s compact) := by
    obtain ho := AlignedScratch.offset_bounds aligned (S s compact)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [ho] : AlignedScratch.offset aligned (S s compact) < 2^64), Nat.mod_eq_of_lt (by omega_using [hws, ho])]
  obtain ek : s₃.gpr .rdi = K s := hg _ (by simp [argRegs])
  obtain er : s₃.gpr .rsi = s.gpr .rsi := hg _ (by simp [argRegs])
  obtain ec : s₃.gpr .rdx = C s := hg _ (by simp [argRegs])
  obtain ey : s₃.gpr .rcx = Y s := hg _ (by simp [argRegs])
  obtain ed : s₃.gpr .r8 = Src s := hg _ (by simp [argRegs])
  have rd : s.rd = [kR M s, srcR s, aR s compact] := hp.rd
  have wr : s.wr = wR s compact := hp.wr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
  simp only [Gcm.X86_64.Stitch.nr, Gcm.X86_64.Stitch.nb, Gcm.X86_64.Stitch.kp,
    Gcm.X86_64.Stitch.cp, Gcm.X86_64.Stitch.yp, Gcm.X86_64.Stitch.sp, Gcm.X86_64.Stitch.op, Gcm.X86_64.Stitch.pp,
    Gcm.X86_64.Stitch.cR, Gcm.X86_64.Stitch.yR, Gcm.X86_64.Stitch.sR, Gcm.X86_64.Stitch.oR,
    Gcm.X86_64.Stitch.pR, ek, er, ec, ey, ed, h10, h11, hq, hrd, hwr]
  exacts [hp.rounds, by omega_using [hq16], ⟨kR M s, by rw [rd]; simp, Region.contains_self _ _⟩,
    ⟨cR s, by rw [wr]; simp, Region.contains_self _ _⟩, ⟨yR s, by rw [wr]; simp, Region.contains_self _ _⟩,
    ⟨srcR s, by rw [rd]; simp, contains_prefix _ hqn⟩, ⟨dR s compact, by rw [wr]; simp, contains_prefix _ hqn⟩,
    ⟨sR s compact, by rw [wr]; simp, Offset.contains_base _ (by have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [this]) (by have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [ts])⟩,
    hp.k_c, hp.k_y, hp.k_d.sub_right pd, hp.k_s.sub_right ps,
    hp.c_r.symm.sub_left pr, hp.y_r.symm.sub_left pr, hp.layout.imp_right (fun apart => (apart.sub_left pr).sub_right pd),
    (hp.r_s.sub_left pr).sub_right ps, hp.c_d.symm.sub_left pd, hp.y_d.symm.sub_left pd,
    (hp.d_s.sub_left pd).sub_right ps, hp.c_s.symm.sub_left ps, hp.y_s.symm.sub_left ps, hp.c_y,
    by have := hp.w_r; omega_using [hqle, this], by have := hp.w_d; omega_using [hqle, this], hp.w_k, by rw [ts]; have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [hws, this],
    M.frame hf₃ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hp.k_s.sub_right kR'_sub) hp.w_k hp.ok]

omit hp in
/-- `Mid` after the out-of-place loops, from what they leave. -/
private theorem postToFacts {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {q : Nat} {s₃ s₄ : State} (hqn : q ≤ n s) (h9 : s₃.gpr .r9 = BitVec.ofNat 64 q)
    (hg : ∀ r ∈ argRegs, s₃.gpr r = s.gpr r) (hcs : ∀ r ∈ calleeSaved, s₃.gpr r = s.gpr r)
    (h10 : s₃.gpr .r10 = Dst s compact) (h11 : s₃.gpr .r11 = S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact)))
    (hf₃ : Frame [kR' s compact] s.mem s₃.mem)
    (P : EPostTo s₃ s₄) : (∀ r ∈ calleeSaved, s₄.gpr r = s.gpr r) ∧
      Frame (wR s compact) s.mem s₄.mem ∧ blocksAt s₄.mem (Dst s compact) q = ct s q ∧
      blockAt s₄.mem (C s) = Nat.repeat inc32 q (cb s) ∧
      blockAt s₄.mem (Y s) = ghashFrom (hk s) (y₀ s) (ct s q) ∧
      (∀ k, Kept s k s₃.mem compact → Kept s k s₄.mem compact) := by
  obtain hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
  have data := P.data
  have ctr := P.ctr
  have frame := P.frame
  have y := P.y
  obtain hq9 : (s₃.gpr .r9).toNat = q := by rw [h9, toNat_ofNat_of_lt (by omega_using [hqn, hn])]
  obtain ek : s₃.gpr .rdi = K s := hg _ (by simp [argRegs])
  obtain er : s₃.gpr .rsi = s.gpr .rsi := hg _ (by simp [argRegs])
  obtain ec : s₃.gpr .rdx = C s := hg _ (by simp [argRegs])
  obtain ey : s₃.gpr .rcx = Y s := hg _ (by simp [argRegs])
  obtain ed : s₃.gpr .r8 = Src s := hg _ (by simp [argRegs])
  simp only [Gcm.X86_64.Stitch.cR, Gcm.X86_64.Stitch.yR, Gcm.X86_64.Stitch.oR, Gcm.X86_64.Stitch.pR,
    Gcm.X86_64.Stitch.cp, Gcm.X86_64.Stitch.yp, Gcm.X86_64.Stitch.op, Gcm.X86_64.Stitch.pp,
    Gcm.X86_64.Stitch.nb, ec, ey, h10, h11, hq9] at frame
  simp only [Gcm.X86_64.Stitch.op, Gcm.X86_64.Stitch.sp, Gcm.X86_64.Stitch.nb, Gcm.X86_64.Stitch.cb,
    Gcm.X86_64.Stitch.cp, Gcm.X86_64.Stitch.ciph, Gcm.X86_64.Stitch.sch, Gcm.X86_64.Stitch.nr,
    Gcm.X86_64.Stitch.kp, ek, er, ec, ed, h10, hq9] at data
  simp only [Gcm.X86_64.Stitch.cp, Gcm.X86_64.Stitch.cb, Gcm.X86_64.Stitch.nb, ec, hq9] at ctr
  simp only [Gcm.X86_64.Stitch.yp, Gcm.X86_64.Stitch.hk, Gcm.X86_64.Stitch.y₀, Gcm.X86_64.Stitch.kp,
    Gcm.X86_64.Stitch.op, Gcm.X86_64.Stitch.nb, ey, ek, h10, hq9] at y
  obtain kd : ∀ r ∈ [kR' s compact], (kR M s).Disjoint r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hp.k_s.sub_right kR'_sub
  obtain hRb : 16 * (R s + 1) ≤ 256 := by rcases hp.rounds with h | h | h <;> simp only [R, h] <;> decide
  obtain eK : Spec.Aes.bytesAt s₃.mem (K s) (16 * (R s + 1)) = Spec.Aes.bytesAt s.mem (K s) (16 * (R s + 1)) :=
    bytesAt_frame hf₃ (fun r hr => (kd r hr).sub_left (Region.sub_prefix (Nat.le_trans hRb M.ge)))
      (by have := hp.w_k; have := M.ge; omega_using [hRb])
  obtain eH : blockAt s₃.mem (K s + 240) = hk s :=
    block_kR' hf₃ ((hp.k_s.sub_right kR'_sub).sub_left (Offset.sub_base (d := 240) _ (by have := M.ge; omega_using [this])))
  obtain eC : blockAt s₃.mem (C s) = cb s := block_kR' hf₃ (kR'_disj hp _ (by simp)).symm
  obtain eY : blockAt s₃.mem (Y s) = y₀ s := block_kR' hf₃ (kR'_disj hp _ (by simp)).symm
  obtain pr : Region.Sub ⟨Src s, 16 * q⟩ (srcR s) := Region.sub_prefix (by omega_using [hqn])
  obtain eS : blocksAt s₃.mem (Src s) q = blocksAt s.mem (Src s) q := blocksAt_frame hf₃ (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (hp.r_s.sub_left pr).sub_right kR'_sub)
    (by have := hp.w_r; omega_using [hqn, this])
  rw [eK, eC, eS] at data
  rw [eC] at ctr
  rw [eH, eY, data] at y
  obtain pd : Region.Sub ⟨Dst s compact, 16 * q⟩ (dR s compact) := Region.sub_prefix (by omega_using [hqn])
  obtain sk : Region.Disjoint (kR' s compact) ⟨S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact)), 1024⟩ :=
    Offset.base_disjoint _ (by have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [this]) (by have := hp.w_s; have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [this])
  obtain fk : ∀ r ∈ [cR s, yR s, (⟨Dst s compact, 16 * q⟩ : Region), (⟨S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact)), 1024⟩ : Region)],
      (kR' s compact).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact kR'_disj hp _ (by simp)
    · exact kR'_disj hp _ (by simp)
    · exact (kR'_disj hp (dR s compact) (by simp)).sub_right pd
    · exact sk
  obtain fw : Frame (wR s compact) s.mem s₄.mem := by
    refine (frame_kR' hf₃).trans (frame.sub fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨cR s, by simp, fun _ h => h⟩
    · exact ⟨yR s, by simp, fun _ h => h⟩
    · exact ⟨dR s compact, by simp, pd⟩
    · exact ⟨sR s compact, by simp, Offset.sub_base _ (by have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [this])⟩
  refine ⟨?_, fw, data, ctr, y, fun _ h => h.frame frame fk⟩
  intro r hr
  have hr' : r ≠ .rax ∧ r ≠ .rdx ∧ r ≠ .r8 ∧ r ≠ .r9 ∧ r ≠ .r10 := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [P.gpr r hr'.1 hr'.2.1 hr'.2.2.1 hr'.2.2.2.1 hr'.2.2.2.2]; exact hcs r hr

omit hp in
/-- `cmp r9, 16`. -/
theorem cmp16_ok {s₁ : State} (h9 : s₁.gpr .r9 = s.gpr .r9) :
    WP isa (.block [.alu .cmp .r9 (imm 16)]) s₁ fun s₂ => s₂.gpr = s₁.gpr ∧ s₂.mem = s₁.mem ∧
      s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr ∧ s₂.cf = some (decide (n s < 16)) := by
  obtain e16 : BitVec.signExtend 64 (BitVec.ofNat 32 16) = 16 := by decide
  apply WP.of_runBlock
  simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags, State.setFlags,
    isa, e16, h9, Option.bind_some, Option.some.injEq, exists_eq_left']
  simp

omit hp in
def minimumFor (minimum count : Nat) : Nat :=
  if minimum = 5 then (if count % 4 = 0 then 16 else 5) else minimum

omit hp in
theorem cmpMinimum_ok {minimum : Nat} (cut : (minimum = 2 ∨ minimum = 5) ∨ minimum = 16)
    {s₁ : State} (h9 : s₁.gpr .r9 = s.gpr .r9) :
    WP isa (compareCount minimum) s₁ fun s₂ => s₂.gpr = s₁.gpr ∧ s₂.mem = s₁.mem ∧
      s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr ∧ s₂.cf = some (decide (n s < minimumFor minimum (n s))) := by
  rcases cut with (rfl | rfl) | rfl
  · have e : BitVec.signExtend 64 (BitVec.ofNat 32 2) = 2 := by decide
    change WP isa (.block [.alu .cmp .r9 (imm 2)]) s₁ _
    apply WP.of_runBlock
    simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags, State.setFlags,
      isa, e, h9, Option.bind_some, Option.some.injEq, exists_eq_left']
    simp [minimumFor,n]
  · refine WP.seq (WP.mono (Blocks.test3_ok (s := s) h9) fun t ⟨g,m,rd,wr,z⟩ => ?_)
    refine WP.ite (decide (n s % 4 = 0)) (by simp only [eval,z]) (fun he => ?_) (fun he => ?_)
    · have hc : n s % 4 = 0 := by simpa using he
      exact WP.mono (cmp16_ok (s := s) (g ▸ h9)) fun _ ⟨g',m',rd',wr',f⟩ =>
        ⟨g'.trans g,m'.trans m,rd'.trans rd,wr'.trans wr,by simpa [minimumFor,hc] using f⟩
    · have hc : n s % 4 ≠ 0 := by simpa using he
      have e : BitVec.signExtend 64 (BitVec.ofNat 32 5) = 5 := by decide
      apply WP.of_runBlock
      simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags, State.setFlags,
        isa, e, g, h9, m, rd, wr, Option.bind_some, Option.some.injEq, exists_eq_left']
      simp [minimumFor,hc,n]
  · exact cmp16_ok h9

end

end VG.Proof.AesGcm.X86_64.BlocksTo

end

end

/-! ### `AesGcm.X86_64.BlocksTo.Tail`, which this module and modules that import it used -/

section

/-! ### `AesGcm.X86_64.BlocksTo.Copy`, which this module and modules that import it used -/

section

/-!
# AES-GCM out of place on x86-64: copying blocks (`BlocksTo.copyBlocks`)

Untrusted: everything here is checked by Lean. `copyBlocks` copies `k ≥ 1`
blocks from `rsi` to `rdi`, 16 bytes at a time through `xmm0`, with the
index in `r10` and the blocks left in `rcx` (`copyBlocks_wp`); the buffers do
not overlap.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.BlocksTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.BlocksTo VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Proof.Cmac.Stream (bytesAt_append)

/-- What the loop needs of the state: `k` blocks at `Sp` to copy to `Dp`. -/
structure CopyPre (s : State) (Sp Dp : Addr) (k : Nat) : Prop where
  rsi : s.gpr .rsi = Sp
  rdi : s.gpr .rdi = Dp
  rcx : s.gpr .rcx = BitVec.ofNat 64 k
  pos : 1 ≤ k
  lt : 16 * k < 2 ^ 64
  rd : Covers [⟨Sp, 16 * k⟩] (s.rd ++ s.wr)
  wr : Covers [⟨Dp, 16 * k⟩] s.wr
  disj : (⟨Sp, 16 * k⟩ : Region).Disjoint ⟨Dp, 16 * k⟩

theorem copyStep_ok (s : State) {Sp Dp : Addr} {j w : Nat} (hs : s.gpr .rsi = Sp) (hd : s.gpr .rdi = Dp)
    (h10 : s.gpr .r10 = BitVec.ofNat 64 j) (hcx : s.gpr .rcx = BitVec.ofNat 64 w)
    (rq : InRegions (s.rd ++ s.wr) (Sp + BitVec.ofNat 64 j) 16) (wq : InRegions s.wr (Dp + BitVec.ofNat 64 j) 16) :
    ∃ s', runBlock isa [.movdquLoad .xmm0 srcB, .movdquStore dstB .xmm0, .alu .add .r10 (imm 16),
        .alu .sub .rcx (imm 1)] s = some s' ∧
      s'.mem = s.mem.writeW (Dp + BitVec.ofNat 64 j) (s.mem.readW (Sp + BitVec.ofNat 64 j) 128) ∧
      s'.gpr .r10 = BitVec.ofNat 64 j + 16 ∧ s'.gpr .rcx = BitVec.ofNat 64 w - 1 ∧
      s'.zf = some (BitVec.ofNat 64 w - 1 == 0) ∧
      (∀ r, r ≠ .r10 → r ≠ .rcx → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have e₁ : s.gpr .rsi + s.gpr .r10 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0 = Sp + BitVec.ofNat 64 j := by
    rw [hs, h10, BitVec.mul_one]; simp
  have e₂ : s.gpr .rdi + s.gpr .r10 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0 = Dp + BitVec.ofNat 64 j := by
    rw [hd, h10, BitVec.mul_one]; simp
  refine ⟨_, by mrun [srcB, dstB, e₁, e₂, rq, wq], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mem_setReg, mem_arithFlags, mem_setXmm, xmm_setXmm', ite_true]
  · simp [gpr_setReg, gpr_setXmm, h10]
  · simp [gpr_setReg, gpr_setXmm, hcx]
  · simp [gpr_setReg, gpr_setXmm, hcx]
  · intro r h₁ h₂; simp [gpr_setReg, gpr_setXmm, h₁, h₂]
  all_goals rfl

/-- What the loop keeps: the first `j` bytes copied. -/
structure CInv (s t : State) (Sp Dp : Addr) (j : Nat) : Prop where
  r10 : t.gpr .r10 = BitVec.ofNat 64 j
  mem : t.mem = writeBytes s.mem Dp (bytesAt s.mem Sp j)
  keep : ∀ r, r ≠ .r10 → r ≠ .rcx → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr

/-- The block at `Sp + j` is not in the bytes copied so far. -/
theorem CInv.readW {s t : State} {Sp Dp : Addr} {j L : Nat} (h : CInv s t Sp Dp j)
    (hd : (⟨Sp, L⟩ : Region).Disjoint ⟨Dp, L⟩) (hj : j + 16 ≤ L) (hL : L < 2 ^ 64) :
    t.mem.readW (Sp + BitVec.ofNat 64 j) 128 = s.mem.readW (Sp + BitVec.ofNat 64 j) 128 := by
  refine Mem.readW_congr fun k hk => ?_
  rw [h.mem]
  refine (writeBytes_frame s.mem Dp (bytesAt s.mem Sp j) (R := ⟨Dp, j⟩)
    (by rw [Proof.Cmac.bytesAt_length]; exact Region.contains_self _ _)) _ fun r hr hcon => ?_
  simp only [List.mem_singleton] at hr; subst hr
  simp only [Offset.add_add] at hcon
  exact hd _ (Offset.contains_base Sp (show j + k + 1 ≤ L by omega_using [hj, hk]) (by omega_using [hj, hL, hk]))
    (Region.sub_prefix (show j ≤ L by omega_using [hj]) _ hcon)

theorem copyBlocks_wp (s : State) {Sp Dp : Addr} {k : Nat} (h : CopyPre s Sp Dp k) :
    WP isa copyBlocks s fun s' => s'.mem = writeBytes s.mem Dp (bytesAt s.mem Sp (16 * k)) ∧
      (∀ r, r ≠ .r10 → r ≠ .rcx → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨s₁, run₁, r10₁, g₁⟩ : ∃ s₁, runBlock isa [.alu32 .xor .r10 (.reg .r10)] s = some s₁ ∧
      s₁.gpr .r10 = BitVec.ofNat 64 0 ∧ s₁ = (arithFlags s (0#32) false false).setReg .r10 (BitVec.setWidth 64 (BitVec.ofNat 32 0)) :=
    ⟨_, by simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32_xor_self, State.setReg32], by simp [gpr_setReg, gpr_arithFlags], rfl⟩
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  subst g₁
  have hL := h.lt
  refine WP.loop (M := isa) (c := .ne)
    (fun (w : Nat) (t : State) => ∃ i, w = k - i ∧ i < k ∧ CInv s t Sp Dp (16 * i) ∧
      t.gpr .rcx = BitVec.ofNat 64 (k - i)) ?_ (k - 0) _
    ⟨0, rfl, h.pos, ⟨r10₁, by simp [bytesAt, writeBytes_nil, mem_setReg, mem_arithFlags], fun r h₁ h₂ => by simp [gpr_setReg, gpr_arithFlags, h₁],
      rfl, rfl⟩, by simp [gpr_setReg, gpr_arithFlags, h.rcx]⟩
  rintro w t ⟨i, rfl, hi, ht, hcx⟩
  have hin : 16 * i + 16 ≤ 16 * k := by omega_using [hi]
  have cov (rs : List Region) (P : Addr) (hc : Covers [⟨P, 16 * k⟩] rs) : InRegions rs (P + BitVec.ofNat 64 (16 * i)) 16 :=
    hc _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base P hin (by omega_using [hL, hi])⟩
  obtain ⟨t', run', mem', r10', rcx', zf', g', rd', wr'⟩ := copyStep_ok t (Sp := Sp) (Dp := Dp) (j := 16 * i)
    (w := k - i) (by rw [ht.keep _ (by decide) (by decide), h.rsi]) (by rw [ht.keep _ (by decide) (by decide), h.rdi])
    ht.r10 hcx (by rw [ht.rd, ht.wr]; exact cov _ _ h.rd) (by rw [ht.wr]; exact cov _ _ h.wr)
  refine WP.of_runBlock ⟨t', run', ?_⟩
  have hb : (List.range 16).map (fun j => (s.mem.readW (Sp + BitVec.ofNat 64 (16 * i)) 128).extractLsb' (8 * j) 8) =
      bytesAt s.mem (Sp + BitVec.ofNat 64 (16 * i)) 16 := by
    simp only [bytesAt]
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    rw [← Mem.extractLsb'_read s.mem _ (n := 16) hj]
    rfl
  have hmem : t'.mem = writeBytes s.mem Dp (bytesAt s.mem Sp (16 * (i + 1))) := by
    rw [mem', ht.readW h.disj hin (by omega_using [hL]), ht.mem, writeW_eq_writeBytes, hb,
      show 16 * (i + 1) = 16 * i + 16 by omega_using [], bytesAt_append,
      ← writeBytes_append _ _ _ _ (by simp [Proof.Cmac.bytesAt_length]; omega_using [hL, hi]), Proof.Cmac.bytesAt_length]
  have hsub : BitVec.ofNat 64 (k - i) - 1 = BitVec.ofNat 64 (k - (i + 1)) := by
    rw [show k - i = (k - (i + 1)) + 1 by omega_using [hi], ← succ_ofNat, BitVec.add_sub_cancel]
  have hcx' : t'.gpr .rcx = BitVec.ofNat 64 (k - (i + 1)) := by rw [rcx', hsub]
  have hz : t'.zf = some (decide (i + 1 = k)) := by
    rw [zf', hsub]
    by_cases he : i + 1 = k
    · rw [he, Nat.sub_self]; simp
    · have : BitVec.ofNat 64 (k - (i + 1)) ≠ 0 := fun e => by
        have := congrArg BitVec.toNat e
        rw [toNat_ofNat_of_lt (by omega_using [hL])] at this; simp at this; omega_using [hi, he, this]
      rw [beq_eq_false_iff_ne.mpr this]; simp [he]
  have ht' : CInv s t' Sp Dp (16 * (i + 1)) :=
    ⟨by rw [r10', show 16 * (i + 1) = 16 * i + 16 by omega_using [], BitVec.ofNat_add]; rfl, hmem,
      fun r h₁ h₂ => by rw [g' r h₁ h₂, ht.keep r h₁ h₂], by rw [rd', ht.rd], by rw [wr', ht.wr]⟩
  by_cases he : i + 1 = k
  · left
    refine ⟨(maskBlocks_wp.eval_ne hz).trans (by simp [he]), ?_, ht'.keep, ht'.rd, ht'.wr⟩
    rw [ht'.mem, he]
  · right
    exact ⟨(maskBlocks_wp.eval_ne hz).trans (by simp [he]), k - (i + 1), by omega_using [hi], i + 1, rfl, by omega_using [hi, he], ht', hcx'⟩

end VG.Proof.AesGcm.X86_64.BlocksTo

end

end

/-!
# AES-GCM on whole blocks out of place, x86-64: the blocks left

Untrusted: everything here is checked by Lean. From `Mid s q q`, the
`n - q` blocks left, if any, are copied from the plaintext to the output
(`copyBlocks_wp`) and encrypted and hashed there by a call of
`vg_aes_gcm_encrypt_blocks` (`blkE_call`), with `scratch` pushed for it
(`tail_ok`). Counter mode and GHASH of the two parts make those of all the
blocks (`ctr32_append`, `ghashFrom_append`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.BlocksTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.BlocksTo VG.WriteBytes
open VG.Impl.AesGcm.X86_64.Blocks (argCtx argRounds argCtr argY argN)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode SPreTo EPostTo)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32 aesWith)

/-- What the function returns with. -/
def Done (s s' : State) (compact : Bool := false) : Prop :=
  gprPreserved s s' ∧ Proof.AesGcm.blocksPostAt (Dst s compact) s s'

section
variable {M : CtxMode} {s : State} (hp : BT M s)
include hp

omit hp in
/-- The output is not all of memory: the key context is apart from it. -/
theorem n16_lt {aliasOK compact : Bool} (hp : BT M s aliasOK compact) : n s * 16 < 2 ^ 64 := by
  have hw := hp.w_d
  refine Nat.lt_of_not_le fun hge => hp.k_d (K s) ?_ ?_
  · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; have := M.ge; omega_arith
  · simp only [Region.Contains]
    have := (K s - Dst s compact).isLt
    omega_arith

omit hp in
/-- A piece that consumes the whole message can return directly. It only
loads the destination and scratch arguments before entering the fused loop. -/
theorem fusedWhole_ok {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {aligned : Bool} {lo : Nat} {piece : Prog isa} (hlen : lo ≤ n s)
    (ok : ∀ t, SPreTo M t lo → WP isa piece t (EPostTo t)) :
    WP isa (.seq (.block (pointers compact ++ Blocks.scratchSetup aligned)) piece) s (fun t => Done s t compact) := by
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (pointers_ok hp) fun t ⟨scr, dst, regs, mem, rd, wr⟩ => ?_
  refine WP.mono (Blocks.scratch_ok (aligned := aligned) t) fun u ⟨scr', regs', mem', rd', wr'⟩ => ?_
  have keep : ∀ r, r ≠ .r11 → r ≠ .r10 → u.gpr r = s.gpr r :=
    fun r a b => (regs' r a).trans (regs r a b)
  have args : ∀ r ∈ argRegs, u.gpr r = s.gpr r := by
    intro r hr
    simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact keep _ (by decide) (by decide)
  have saved : ∀ r ∈ calleeSaved, u.gpr r = s.gpr r := by
    intro r hr
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact keep _ (by decide) (by decide)
  have hn : u.gpr .r9 = BitVec.ofNat 64 (n s) := by
    rw [keep _ (by decide) (by decide)]; exact ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm
  have out := (regs' .r10 (by decide)).trans dst
  have work : u.gpr .r11 = S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact)) := by
    rw [scr', scr]; exact AlignedScratch.ptr_eq aligned _ hp.w_s
  have frame : Frame [kR' s compact] s.mem u.mem := by rw [mem', mem]; exact Frame.refl _ _
  refine WP.mono (ok u (spreTo_of hp hlen (Nat.le_refl _) hn args out work
    (rd'.trans rd) (wr'.trans wr) frame)) fun v post => ?_
  obtain ⟨saved', writes, data, ctr, y, _⟩ :=
    postToFacts hp (Nat.le_refl _) hn args saved out work frame post
  exact ⟨⟨saved', keep_r hp writes⟩, data, ctr, y⟩

omit hp in
/-- With nothing left, `Mid` is the end. -/
theorem done_of {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {q : Nat} {st : State} (h : Mid s q q st compact) (h0 : n s - q = 0) : Done s st compact := by
  obtain hq : q = n s := by have := h.q_le; omega_arith
  subst hq
  exact ⟨⟨h.saved, keep_r hp h.frame⟩, h.data, h.ctr, h.y⟩

omit hp in
/-- `scratch` on the stack, at `Mid`. -/
theorem mid_S {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {q k : Nat} {st : State} (h : Mid s q k st compact) :
    st.mem.readW (st.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 = S s compact ∧
      InRegions (st.rd ++ st.wr) (st.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 8 := by
  rw [h.rsp, h.rd, h.wr]
  cases compact
  · exact ⟨keep_a hp h.frame (i := 2) (by decide), a_in hp (i := 2) (by decide)⟩
  · exact ⟨keep_a hp h.frame (i := 0) (by decide), a_in hp (i := 0) (by decide)⟩

omit hp in
/-- The head of `tail`: `rcx` the number of blocks left, `ZF` if none. -/
theorem tailHead_ok {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {q : Nat} {st : State} (h : Mid s q q st compact) :
    WP isa (.block [.mov .r11 (.mem (at_ .rsp (if compact then 8 else 24))), .mov .rcx (.mem (at_ .r11 argN)), .alu .test .rcx (.reg .rcx)])
      st fun st' => Mid s q q st' compact ∧ st'.zf = some (decide (n s - q = 0)) ∧
        st'.gpr .r11 = S s compact ∧ st'.gpr .rcx = BitVec.ofNat 64 (n s - q) ∧ st'.mem = st.mem := by
  obtain hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
  obtain ⟨hS, a₂⟩ := mid_S hp h
  obtain r₆ : InRegions (st.rd ++ st.wr) (S s compact + BitVec.ofNat 64 40) 8 := by rw [h.rd, h.wr]; exact s_in' hp (by decide)
  obtain hz := and_self_beq (show n s - q < 2 ^ 64 by omega_arith)
  apply WP.of_runBlock
  refine ⟨_, by simp only [argN]; xrun [a₂, hS, r₆, h.kept.n], ?_, by simp only [zf_arithFlags, hz],
    by simp [gpr_setReg, gpr_arithFlags], by simp [gpr_setReg, gpr_arithFlags], by rfl⟩
  exact h.slots hp (by simp [gpr_setReg, gpr_arithFlags]) (fun r hr => by
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [gpr_setReg, gpr_arithFlags])
    h.kept (Frame.refl _ _) rfl rfl

omit hp in
/-- The stack below the stack pointer after the push, as the call sees it. -/
theorem pushed_tR {st : State} (hsp : st.gpr .rsp = SP s) :
    (⟨(pushed [.rax] st).gpr .rsp - 16, 24⟩ : Region) = tR s := by
  rw [pushed_rsp, hsp]
  show (⟨SP s - BitVec.ofNat 64 8 - 16, 24⟩ : Region) = ⟨SP s - BitVec.ofNat 64 24, 24⟩
  rw [← Offset.sub_add_eq]; rfl

end

end VG.Proof.AesGcm.X86_64.BlocksTo

end

end

/-! ### `AesGcm.X86_64.BlocksTo.CT`, which this module and modules that import it used -/

section

/-!
# AES-GCM on whole blocks out of place, x86-64: constant time

Untrusted: everything here is checked by Lean. Two runs from states with the
same public arguments go through the same pieces: each load of `scratch`
from the stack gives both the same pointer (`rel_r11`), after which the taint
analysis checks the piece from it and `rsp`; the interleaved loops are checked
from the arguments in their registers and the output in `r10`; the branch on
the blocks left agrees (`tailHead_ok`); and the copy and the call get the same
pointers and lengths (`blkE_rel`), from what correctness says of each run
(`rel_wp`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.BlocksTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.BlocksTo
open VG.Impl.AesGcm.X86_64.Blocks (argCtx argRounds argCtr argY argN)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

/-- `scratch`, loaded from the stack into `r11`. -/
theorem loadR11_ok {disp : Nat} {s : State} (hr : InRegions (s.rd ++ s.wr) (s.gpr .rsp + BitVec.ofNat 64 disp) 8) :
    WP isa (.block [.mov .r11 (.mem (at_ .rsp disp))]) s fun s' =>
      s'.gpr .r11 = s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 disp) 64 ∧ ∀ r, r ≠ .r11 → s'.gpr r = s.gpr r := by
  refine WP.of_runBlock ⟨_, by xrun [hr], ?_, ?_⟩
  · simp [gpr_setReg]
  · intro r a; simp [gpr_setReg, a]

theorem loadR11_check (compact : Bool) : ∃ hc, (taint.check (Taint.ofRegs [.rsp]) (.block [.mov .r11 (.mem (at_ .rsp (if compact then 8 else 24)))]) hc).isSome =
    true := by cases compact <;> exact ⟨_, by taint_decide⟩

/-- A block that first loads `scratch` into `r11`, from states that agree on
`rs` (with `rsp`) and hold the same pointer there, checked from `r11` and
`rs`. -/
theorem rel_r11At (compact : Bool) {P : State → State → Prop} {l₀ l : List Instr}
    (hl : l₀ = ([.mov .r11 (.mem (at_ .rsp (if compact then 8 else 24)))] : List Instr) ++ l) (rs rs' : List Reg) (hrs : .rsp ∈ rs)
    (hag : ∀ s₁ s₂, P s₁ s₂ → ∀ r ∈ rs, s₁.gpr r = s₂.gpr r)
    (hS : ∀ s₁ s₂, P s₁ s₂ → s₁.mem.readW (s₁.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 =
      s₂.mem.readW (s₂.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 ∧
      InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 8 ∧
      InRegions (s₂.rd ++ s₂.wr) (s₂.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 8)
    (hc : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: rs)) (.block l) hc).map fun τ' =>
      (RegSet.ofList rs').subset τ'.regs && (!false || τ'.flags)) = some true) :
    RelCT isa P (.block l₀) fun s₁ s₂ => ∀ r ∈ rs', s₁.gpr r = s₂.gpr r := by
  subst hl
  have l₁ := RelCT.wpDep (rel_taint (P := P) [.rsp] (fun s₁ s₂ h r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hag _ _ h _ hrs) (loadR11_check compact))
    (F := fun (σ s' : State) => s'.gpr .r11 = σ.mem.readW (σ.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 ∧
      ∀ r, r ≠ .r11 → s'.gpr r = σ.gpr r)
    fun s₁ s₂ h => ⟨loadR11_ok (hS _ _ h).2.1, loadR11_ok (hS _ _ h).2.2⟩
  refine rel_block_split (RelCT.seq l₁ ((rel_regs (.r11 :: rs) rs' false (fun s₁ s₂ h r hr => ?_) hc).mono
    (fun _ _ h => h) fun _ _ h => h.1))
  obtain ⟨-, σ₁, σ₂, hσ, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ := h
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [a₁, a₂]; exact (hS _ _ hσ).1
  · by_cases hx : r = .r11
    · subst hx; rw [a₁, a₂]; exact (hS _ _ hσ).1
    · rw [b₁ r hx, b₂ r hx]; exact hag _ _ hσ r hr

theorem rel_r11 {P : State → State → Prop} {l₀ l : List Instr}
    (hl : l₀ = ([.mov .r11 (.mem (at_ .rsp 24))] : List Instr) ++ l) (rs rs' : List Reg) (hrs : .rsp ∈ rs)
    (hag : ∀ s₁ s₂, P s₁ s₂ → ∀ r ∈ rs, s₁.gpr r = s₂.gpr r)
    (hS : ∀ s₁ s₂, P s₁ s₂ → s₁.mem.readW (s₁.gpr .rsp + BitVec.ofNat 64 24) 64 =
      s₂.mem.readW (s₂.gpr .rsp + BitVec.ofNat 64 24) 64 ∧
      InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .rsp + BitVec.ofNat 64 24) 8 ∧
      InRegions (s₂.rd ++ s₂.wr) (s₂.gpr .rsp + BitVec.ofNat 64 24) 8)
    (hc : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: rs)) (.block l) hc).map fun τ' =>
      (RegSet.ofList rs').subset τ'.regs && (!false || τ'.flags)) = some true) :
    RelCT isa P (.block l₀) fun s₁ s₂ => ∀ r ∈ rs', s₁.gpr r = s₂.gpr r := rel_r11At false hl rs rs' hrs hag hS hc

/-- The blocks of `tail`. -/
abbrev headB : List Instr :=
  [.mov .r11 (.mem (at_ .rsp 24)), .mov .rcx (.mem (at_ .r11 argN)), .alu .test .rcx (.reg .rcx)]
abbrev ptrsB : List Instr := [.mov .rsi (.mem (at_ .r11 argSrc)), .mov .rdi (.mem (at_ .r11 argDst))]
abbrev argsB : List Instr :=
  [.mov .r11 (.mem (at_ .rsp 24)), .mov .rdi (.mem (at_ .r11 argCtx)), .mov .rsi (.mem (at_ .r11 argRounds)),
    .mov .rdx (.mem (at_ .r11 argCtr)), .mov .rcx (.mem (at_ .r11 argY)), .mov .r8 (.mem (at_ .r11 argDst)),
    .mov .r9 (.mem (at_ .r11 argN)), .mov .rax (.reg .r11)]

theorem tail_eq (enc : Fn) : tail enc = .seq (.block headB) (.ite .e (.block [])
    (.seq (.block ptrsB) (.seq copyBlocks (.seq (.block argsB)
      (.frame (.push [.rax]) (.call enc.name enc.code) (.pop .rax 1)))))) := rfl

/-! ## Two runs -/

/-- What two entry states with the same public arguments share. -/
structure Pub (s₀ s₀' : State) (compact : Bool := false) : Prop where
  k : K s₀' = K s₀
  rsi : s₀'.gpr .rsi = s₀.gpr .rsi
  c : C s₀' = C s₀
  y : Y s₀' = Y s₀
  src : Src s₀' = Src s₀
  r9 : s₀'.gpr .r9 = s₀.gpr .r9
  sp : SP s₀' = SP s₀
  dst : Dst s₀' compact = Dst s₀ compact
  sc : S s₀' compact = S s₀ compact

theorem Pub.of {s₀ s₀' : State} (h : Proof.AesGcm.blocksToPub s₀ s₀') : Pub s₀ s₀' :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.symm⟩

theorem Pub.en {s₀ s₀' : State} {compact : Bool} (pb : Pub s₀ s₀' compact) : n s₀' = n s₀ := by simp only [n, pb.r9]
theorem Pub.eR {s₀ s₀' : State} {compact : Bool} (pb : Pub s₀ s₀' compact) : R s₀' = R s₀ := by simp only [R, pb.rsi]
theorem Pub.esq {s₀ s₀' : State} (pb : Pub s₀ s₀') (q : Nat) : sq s₀' q = sq s₀ q := by simp only [sq, pb.src]
theorem Pub.edq {s₀ s₀' : State} (pb : Pub s₀ s₀') (q : Nat) : dq s₀' q = dq s₀ q := by simp only [dq, pb.dst]

/-- The registers of the arguments, which the entry keeps. -/
def args : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp]

theorem entry_check : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (.block entry.tail) hc).map fun τ' =>
    (RegSet.ofList (.r11 :: args)).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem rest_check : ∃ hc, ((taint.check (Taint.ofRegs [.r11, .rsp]) (.block rest.tail) hc).map fun τ' =>
    (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem nil_check : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (.block []) hc).map
    fun τ' => (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem tailHead_check : ∃ hc, ((taint.check (Taint.ofRegs [.r11, .rsp]) (.block headB.tail) hc).map fun τ' =>
    (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem ptrs_check : ∃ hc, (taint.check (Taint.ofRegs [.r11]) (.block ptrsB) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem copy_check : ∃ hc, (taint.check (Taint.ofRegs [.rsi, .rdi, .rcx]) copyBlocks hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem args_check : ∃ hc, ((taint.check (Taint.ofRegs [.r11, .rsp]) (.block argsB.tail) hc).map fun τ' =>
    (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem empty_check : ∃ hc, (taint.check (Taint.ofRegs []) (.block []) hc).isSome = true := ⟨_, by taint_decide⟩

/-- What the entry leaves. -/
def EntryPost (s₀ s₁ : State) : Prop :=
  s₁.gpr .r11 = S s₀ ∧ s₁.gpr .r10 = Dst s₀ ∧ (∀ r, r ≠ .r11 → r ≠ .r10 → s₁.gpr r = s₀.gpr r) ∧
    Kept s₀ 0 s₁.mem ∧ Frame [kR' s₀] s₀.mem s₁.mem ∧ s₁.rd = s₀.rd ∧ s₁.wr = s₀.wr

section
variable {M : CtxMode} {s₀ s₀' : State} (hp : BT M s₀) (hp' : BT M s₀') (pb : Pub s₀ s₀')
include hp hp' pb

omit hp hp' pb in
/-- Loading `scratch` from the stack, in two runs at `Mid`. -/
theorem mid_hS {a b compact : Bool} (hp : BT M s₀ a compact) (hp' : BT M s₀' b compact) (pb : Pub s₀ s₀' compact) {q k q' k' : Nat} {s₁ s₂ : State} (h₁ : Mid s₀ q k s₁ compact) (h₂ : Mid s₀' q' k' s₂ compact) :
    s₁.mem.readW (s₁.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 = s₂.mem.readW (s₂.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 ∧
      InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 8 ∧
      InRegions (s₂.rd ++ s₂.wr) (s₂.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 8 :=
  ⟨by rw [(mid_S hp h₁).1, (mid_S hp' h₂).1, pb.sc], (mid_S hp h₁).2, (mid_S hp' h₂).2⟩

omit hp hp' pb in
theorem mid_rsp {compact : Bool} (pb : Pub s₀ s₀' compact) {q k q' k' : Nat} {s₁ s₂ : State} (h₁ : Mid s₀ q k s₁ compact) (h₂ : Mid s₀' q' k' s₂ compact) :
    ∀ r ∈ [Reg.rsp], s₁.gpr r = s₂.gpr r := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [h₁.rsp, h₂.rsp, pb.sp]

/-- The entry, in two runs. -/
theorem entry_rel : RelCT isa (fun s₁ s₂ => s₁ = s₀ ∧ s₂ = s₀') (.block entry) fun s₁ s₂ =>
    (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ EntryPost s₀ s₁ ∧ EntryPost s₀' s₂ := by
  have ea : ∀ r ∈ args, s₀.gpr r = s₀'.gpr r := by
    intro r hr
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pb.k.symm, pb.rsi.symm, pb.c.symm, pb.y.symm, pb.src.symm, pb.r9.symm, pb.sp.symm]
  refine rel_wp (rel_r11 (l₀ := entry) (l := entry.tail) rfl args (.r11 :: args) (by simp [args])
    (fun _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact ea) (fun _ _ h => by
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨pb.sc.symm, a_in hp (i := 2) (by decide), a_in hp' (i := 2) (by decide)⟩) entry_check)
    (fun _ _ h => h) (fun s h => by subst h; exact entry_ok hp) (fun s h => by subst h; exact entry_ok hp')

end

end VG.Proof.AesGcm.X86_64.BlocksTo

end

end

/-!
# AES-GCM on whole blocks out of place, x86-64: `Verified`

Untrusted: everything here is checked by Lean. Correctness and constant time
of `vg_aes_gcm_encrypt_blocks_to` calling any `vg_aes_gcm_encrypt_blocks` `B`
(with or without out-of-place interleaved loops `st`), its code's static
facts (no load of `mxcsr`, `rsp` kept, 24 bytes of stack), and the shared
contracts of `Spec/Gcm/OutOfPlace.lean`, for the key contexts of
`vg_aes_gcm_init` and `vg_aes_gcm_init_precomputed`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
