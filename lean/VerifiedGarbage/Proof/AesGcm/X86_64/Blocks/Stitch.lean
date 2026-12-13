module

public import VerifiedGarbage.Impl.AesGcm.X86_64.Blocks
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksContract
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.TCB.Mem
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd


/-!
# AES-GCM on whole blocks, x86-64: the setting

Untrusted: everything here is checked by Lean. The arguments of the entry
state `s` (`K`, `C`, `Y`, `D`, `n`, `S`), their regions, and the facts of
`blocksPre` by name (`BP`); the entry, which keeps the arguments in
`scratch` (`entry_ok`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Blocks

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Blocks
open VG.Spec.Gcm (Block blockAt blocksAt)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

section
variable (s : State)

abbrev K : Addr := s.gpr .rdi
abbrev C : Addr := s.gpr .rdx
abbrev Y : Addr := s.gpr .rcx
abbrev D : Addr := s.gpr .r8
abbrev n : Nat := (s.gpr .r9).toNat
abbrev S : Addr := stackArg s 0
abbrev SP : Addr := s.gpr .rsp
abbrev cR : Region := ⟨C s, 16⟩
abbrev yR : Region := ⟨Y s, 16⟩
abbrev dR : Region := ⟨D s, n s * 16⟩
abbrev sR : Region := ⟨S s, 2112⟩
/-- The stack argument `scratch`. -/
abbrev aR : Region := ⟨SP s + BitVec.ofNat 64 8, 8⟩
/-- What the code writes: the counter, `Y`, the data and `scratch`. -/
abbrev wR : List Region := [cR s, yR s, dR s, sR s]

end

/-- The key context, of kind `M`. -/
abbrev kR (M : CtxMode) (s : State) : Region := ⟨K s, M.len⟩

/-- `blocksPreM M`, by name. -/
structure BP (M : CtxMode) (s : State) : Prop where
  rd : s.rd = [kR M s, aR s]
  wr : s.wr = wR s
  k_c : (kR M s).Disjoint (cR s)
  k_y : (kR M s).Disjoint (yR s)
  k_d : (kR M s).Disjoint (dR s)
  k_s : (kR M s).Disjoint (sR s)
  c_y : (cR s).Disjoint (yR s)
  c_d : (cR s).Disjoint (dR s)
  c_s : (cR s).Disjoint (sR s)
  c_a : (cR s).Disjoint (aR s)
  y_d : (yR s).Disjoint (dR s)
  y_s : (yR s).Disjoint (sR s)
  y_a : (yR s).Disjoint (aR s)
  d_s : (dR s).Disjoint (sR s)
  d_a : (dR s).Disjoint (aR s)
  s_a : (sR s).Disjoint (aR s)
  r_c : (⟨SP s, 8⟩ : Region).Disjoint (cR s)
  r_y : (⟨SP s, 8⟩ : Region).Disjoint (yR s)
  r_d : (⟨SP s, 8⟩ : Region).Disjoint (dR s)
  r_s : (⟨SP s, 8⟩ : Region).Disjoint (sR s)
  t_k : (below (SP s) 8).Disjoint (kR M s)
  t_c : (below (SP s) 8).Disjoint (cR s)
  t_y : (below (SP s) 8).Disjoint (yR s)
  t_d : (below (SP s) 8).Disjoint (dR s)
  t_s : (below (SP s) 8).Disjoint (sR s)
  w_k : (K s).toNat + M.len ≤ 2 ^ 64
  w_c : (C s).toNat + 16 ≤ 2 ^ 64
  w_y : (Y s).toNat + 16 ≤ 2 ^ 64
  w_d : (D s).toNat + n s * 16 ≤ 2 ^ 64
  w_s : (S s).toNat + 2112 ≤ 2 ^ 64
  w_sp : (SP s).toNat + 16 ≤ 2 ^ 64
  rounds : (s.gpr .rsi).toNat = 10 ∨ (s.gpr .rsi).toNat = 12 ∨ (s.gpr .rsi).toNat = 14
  ok : M.ok s.mem (K s)

theorem BP.ofM {M : CtxMode} {s : State} (h : Proof.AesGcm.blocksPreM M s) : BP M s := by
  simp only [Proof.AesGcm.blocksPreM, Proof.AesGcm.args, Proof.AesGcm.arg, Proof.AesGcm.ret, Proof.AesGcm.stk,
    Proof.AesGcm.rounds] at h
  obtain hA : stackArgAddr s 0 = s.gpr .rsp + BitVec.ofNat 64 8 := by simp [stackArgAddr]
  rw [hA] at h
  sig_split h
  rename_i a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ a₁₉ a₂₀ a₂₁ a₂₂ a₂₃ a₂₄ a₂₅ a₂₆ a₂₇
    a₂₈ a₂₉ a₃₀ a₃₁ a₃₂
  have a₃₃ := h
  clear h
  exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈, a₁₉, a₂₀, a₂₁, a₂₂, a₂₃,
    a₂₄, a₂₅, a₂₆, a₂₇, a₂₈, a₂₉, a₃₀, a₃₁, a₃₂, a₃₃⟩

/-! ## The arguments kept -/

/-- The arguments kept in `scratch` at `S`: the data and the number of blocks
of what is left after `q` blocks. -/
structure Kept (s : State) (q : Nat) (m : Mem) : Prop where
  ctx : m.readW (S s) 64 = K s
  rounds : m.readW (S s + BitVec.ofNat 64 8) 64 = s.gpr .rsi
  ctr : m.readW (S s + BitVec.ofNat 64 16) 64 = C s
  y : m.readW (S s + BitVec.ofNat 64 24) 64 = Y s
  data : m.readW (S s + BitVec.ofNat 64 32) 64 = D s + BitVec.ofNat 64 (16 * q)
  n : m.readW (S s + BitVec.ofNat 64 40) 64 = BitVec.ofNat 64 (n s - q)

/-- The slots of the arguments kept. -/
abbrev kR' (s : State) : Region := ⟨S s, 48⟩

section
variable {M : CtxMode} {s : State} (hp : BP M s)
include hp

theorem s_in {d k : Nat} (h : d + k ≤ 2112) : InRegions s.wr (S s + BitVec.ofNat 64 d) k :=
  in_off (rs := s.wr) (by rw [hp.wr]; exact covers_of_mem (by simp)) h (by decide)

theorem s_in' {d k : Nat} (h : d + k ≤ 2112) : InRegions (s.rd ++ s.wr) (S s + BitVec.ofNat 64 d) k :=
  in_left (s_in hp h)

theorem a_in : InRegions (s.rd ++ s.wr) (SP s + BitVec.ofNat 64 8) 8 :=
  ⟨aR s, by rw [hp.rd]; simp, Region.contains_self _ _⟩

omit hp in
/-- The slots of the arguments are in `scratch`, apart from the powers. -/
theorem kR'_sub : (kR' s).Sub (sR s) := Region.sub_prefix (by decide)

/-- What a frame of the regions written keeps: the stack argument and the
return address. -/
theorem keep_a {m m' : Mem} (hf : Frame (wR s) m m') : m'.readW (SP s + BitVec.ofNat 64 8) 64 =
    m.readW (SP s + BitVec.ofNat 64 8) 64 :=
  hf.readW (r := aR s) (Region.contains_self _ _) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hp.c_a.symm
    · exact hp.y_a.symm
    · exact hp.d_a.symm
    · exact hp.s_a.symm) (by decide)

theorem keep_r {m m' : Mem} (hf : Frame (wR s) m m') : m'.readW (SP s) 64 = m.readW (SP s) 64 :=
  hf.readW (r := ⟨SP s, 8⟩) (Region.contains_self _ _) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hp.r_c
    · exact hp.r_y
    · exact hp.r_d
    · exact hp.r_s) (by decide)

omit hp in
theorem arg_eq : s.mem.readW (SP s + BitVec.ofNat 64 8) 64 = S s := rfl

/-- The entry: the arguments kept, with `scratch` in `r11`. -/
theorem entry_ok : WP isa (.block entry) s fun s₁ => s₁.gpr .r11 = S s ∧ (∀ r, r ≠ .r11 → s₁.gpr r = s.gpr r) ∧
    Kept s 0 s₁.mem ∧ Frame [kR' s] s.mem s₁.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
  have w₁ := s_in hp (show 0 + 8 ≤ 2112 by decide)
  have w₂ := s_in hp (show 8 + 8 ≤ 2112 by decide)
  have w₃ := s_in hp (show 16 + 8 ≤ 2112 by decide)
  have w₄ := s_in hp (show 24 + 8 ≤ 2112 by decide)
  have w₅ := s_in hp (show 32 + 8 ≤ 2112 by decide)
  have w₆ := s_in hp (show 40 + 8 ≤ 2112 by decide)
  have a₀ := a_in hp
  have sep : ∀ a d : Nat, a + 8 ≤ d ∨ d + 8 ≤ a → a + 8 ≤ 2112 → d + 8 ≤ 2112 →
      Mem.Sep (S s + BitVec.ofNat 64 a) (64 / 8) (S s + BitVec.ofNat 64 d) (64 / 8) :=
    fun a d h ha hd => Offset.sep _ h (by omega_using [ha]) (by omega_using [hd])
  have s₁₂ := sep 0 8 (by decide) (by decide) (by decide)
  have s₁₃ := sep 0 16 (by decide) (by decide) (by decide)
  have s₁₄ := sep 0 24 (by decide) (by decide) (by decide)
  have s₁₅ := sep 0 32 (by decide) (by decide) (by decide)
  have s₁₆ := sep 0 40 (by decide) (by decide) (by decide)
  simp only [BitVec.add_zero] at s₁₂ s₁₃ s₁₄ s₁₅ s₁₆
  have s₂₃ := sep 8 16 (by decide) (by decide) (by decide)
  have s₂₄ := sep 8 24 (by decide) (by decide) (by decide)
  have s₂₅ := sep 8 32 (by decide) (by decide) (by decide)
  have s₂₆ := sep 8 40 (by decide) (by decide) (by decide)
  have s₃₄ := sep 16 24 (by decide) (by decide) (by decide)
  have s₃₅ := sep 16 32 (by decide) (by decide) (by decide)
  have s₃₆ := sep 16 40 (by decide) (by decide) (by decide)
  have s₄₅ := sep 24 32 (by decide) (by decide) (by decide)
  have s₄₆ := sep 24 40 (by decide) (by decide) (by decide)
  have s₅₆ := sep 32 40 (by decide) (by decide) (by decide)
  have hn : BitVec.ofNat 64 (n s - 0) = s.gpr .r9 := by simp
  apply WP.of_runBlock
  refine ⟨_, by simp only [entry, argCtx, argRounds, argCtr, argY, argData, argN]; xrun [a₀, arg_eq, w₁, w₂, w₃, w₄, w₅, w₆],
    ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [gpr_setReg]
  · intro r hr; simp [gpr_setReg, hr]
  all_goals try simp (disch := first | decide | with_reducible assumption) only [gpr_setReg, ite_true, reduceCtorEq, ↓reduceIte,
    Mem.readW_writeW_self64, Mem.readW_writeW_sep, Nat.mul_zero, BitVec.add_zero, hn]
  · have c : ∀ d, 0 ≤ d → d + 8 ≤ 48 → (kR' s).Contains (S s + BitVec.ofNat 64 d) (64 / 8) :=
      fun d _ h₂ => Offset.contains_base _ h₂ (by omega_using [h₂])
    have c0 : (kR' s).Contains (S s) (64 / 8) := by simpa using c 0 (by decide) (by decide)
    exact ((((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ c0).writeW
      (List.mem_singleton_self _) _ (c 8 (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (c 16 (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (c 24 (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (c 32 (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (c 40 (by decide) (by decide))

end

end VG.Proof.AesGcm.X86_64.Blocks

end

/-!
# AES-GCM on whole blocks, x86-64: after the first blocks

Untrusted: everything here is checked by Lean. `Mid s q k ys` holds once the
first `q` blocks are encrypted (or decrypted) and `ys` hashed, with the
arguments kept for the rest after `k` blocks: after the entry (`mid_entry`,
with `q = k = 0`), and after `rest` (`rest_ok`, `k = q`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Blocks

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Blocks
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)

section
variable (s : State)

abbrev R : Nat := (s.gpr .rsi).toNat
abbrev ciph : Block → Block := ctxCiph s.mem (K s) (R s)
abbrev cb : Block := blockAt s.mem (C s)
abbrev hk : Block := ctxH s.mem (K s)
abbrev y₀ : Block := blockAt s.mem (Y s)
/-- Where the data left after `q` blocks starts. -/
abbrev dq (q : Nat) : Addr := D s + BitVec.ofNat 64 (16 * q)

end

/-- The first `q` blocks done and `ys` hashed, the arguments kept for what
is left after `k` blocks. -/
structure Mid (s : State) (q k : Nat) (ys : List Block) (st : State) : Prop where
  q_le : q ≤ n s
  rsp : st.gpr .rsp = SP s
  saved : ∀ r ∈ calleeSaved, st.gpr r = s.gpr r
  rd : st.rd = s.rd
  wr : st.wr = s.wr
  kept : Kept s k st.mem
  frame : Frame (wR s) s.mem st.mem
  data : blocksAt st.mem (D s) q = ctr32 (ciph s) (cb s) (blocksAt s.mem (D s) q)
  rest : blocksAt st.mem (dq s q) (n s - q) = blocksAt s.mem (dq s q) (n s - q)
  ctr : blockAt st.mem (C s) = Nat.repeat inc32 q (cb s)
  y : blockAt st.mem (Y s) = ghashFrom (hk s) (y₀ s) ys

section
variable {M : CtxMode} {s : State} (hp : BP M s)
include hp

/-- The slots of the arguments are apart from the other regions written. -/
theorem kR'_disj : ∀ r ∈ [cR s, yR s, dR s], (kR' s).Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (hp.c_s.sub_right (kR'_sub (s := s))).symm
  · exact (hp.y_s.sub_right (kR'_sub (s := s))).symm
  · exact (hp.d_s.sub_right (kR'_sub (s := s))).symm

omit hp in
theorem Kept.frame {k : Nat} {m m' : Mem} (h : Kept s k m) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (kR' s).Disjoint r) : Kept s k m' := by
  have e : ∀ d, d + 8 ≤ 48 → m'.readW (S s + BitVec.ofNat 64 d) 64 = m.readW (S s + BitVec.ofNat 64 d) 64 :=
    fun d h₁ => hf.readW (Offset.contains_base _ h₁ (by omega_using [h₁])) hd (by decide)
  have e0 : m'.readW (S s) 64 = m.readW (S s) 64 := by simpa using e 0 (by decide)
  exact ⟨by rw [e0]; exact h.ctx, by rw [e 8 (by decide)]; exact h.rounds,
    by rw [e 16 (by decide)]; exact h.ctr, by rw [e 24 (by decide)]; exact h.y,
    by rw [e 32 (by decide)]; exact h.data, by rw [e 40 (by decide)]; exact h.n⟩

omit hp in
/-- A frame of `scratch`'s slots keeps a block apart from them. -/
theorem block_kR' {m m' : Mem} (hf : Frame [kR' s] m m') {p : Addr} (hd : (⟨p, 16⟩ : Region).Disjoint (kR' s)) :
    blockAt m' p = blockAt m p :=
  blockAt_frame hf fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd

theorem mid_entry {s₁ : State} (hg : ∀ r, r ≠ .r11 → s₁.gpr r = s.gpr r)
    (hk : Kept s 0 s₁.mem) (hf : Frame [kR' s] s.mem s₁.mem) (hrd : s₁.rd = s.rd) (hwr : s₁.wr = s.wr) :
    Mid s 0 0 [] s₁ := by
  have hfw : Frame (wR s) s.mem s₁.mem :=
    hf.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨sR s, by simp, kR'_sub⟩
  refine ⟨Nat.zero_le _, hg _ (by decide), fun r hr => hg r ?_, hrd, hwr, hk, hfw, rfl, ?_, ?_, ?_⟩
  · intro e; subst e; simp [calleeSaved] at hr
  · simp only [dq, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    have hd : (⟨D s, 16 * n s⟩ : Region).Disjoint (kR' s) := by
      rw [Nat.mul_comm]; exact (kR'_disj hp (dR s) (by simp)).symm
    exact blocksAt_frame hf (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd) (by
      have := hp.w_d; omega_using [this])
  · exact block_kR' hf (kR'_disj hp _ (by simp)).symm
  · exact block_kR' hf (kR'_disj hp _ (by simp)).symm

/-- `Mid` through a frame of `scratch`'s slots that keeps the registers but
`r11`, `r8` and `rax`. -/
theorem Mid.slots {q k k' : Nat} {ys : List Block} {st st' : State} (h : Mid s q k ys st)
    (hg : ∀ r, r ≠ .r11 → r ≠ .r8 → r ≠ .rax → st'.gpr r = st.gpr r) (hk : Kept s k' st'.mem)
    (hf : Frame [kR' s] st.mem st'.mem) (hrd : st'.rd = st.rd) (hwr : st'.wr = st.wr) : Mid s q k' ys st' := by
  have hfw : Frame (wR s) st.mem st'.mem :=
    hf.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨sR s, by simp, kR'_sub⟩
  refine ⟨h.q_le, by rw [hg _ (by decide) (by decide) (by decide), h.rsp], fun r hr => ?_, hrd.trans h.rd,
    hwr.trans h.wr, hk, h.frame.trans hfw, ?_, ?_, ?_, ?_⟩
  · rw [hg r (fun e => by subst e; simp [calleeSaved] at hr) (fun e => by subst e; simp [calleeSaved] at hr)
      (fun e => by subst e; simp [calleeSaved] at hr), h.saved r hr]
  · rw [← h.data]
    exact blocksAt_frame hf (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (kR'_disj hp (dR s) (by simp)).symm.sub_left (Region.sub_prefix (by have := h.q_le; omega_using [this])))
      (by have := hp.w_d; have := h.q_le; omega_arith)
  · rw [← h.rest]
    exact blocksAt_frame hf (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (kR'_disj hp (dR s) (by simp)).symm.sub_left (Offset.sub_base (D s) (by have := h.q_le; omega_using [this])))
      (by have := hp.w_d; have := h.q_le; omega_arith)
  · rw [← h.ctr]; exact block_kR' hf (kR'_disj hp _ (by simp)).symm
  · rw [← h.y]; exact block_kR' hf (kR'_disj hp _ (by simp)).symm

/-- `rest`: the arguments of the `n mod 16` blocks after the first
`16 ⌊n / 16⌋`. -/
theorem rest_ok {q : Nat} (hq : q = n s - n s % 16) {ys : List Block} {st : State} (h : Mid s q 0 ys st) :
    WP isa (.block rest) st (Mid s q q ys) := by
  have hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
  have a₀ : InRegions (st.rd ++ st.wr) (st.gpr .rsp + BitVec.ofNat 64 8) 8 := by
    rw [h.rd, h.wr, h.rsp]; exact a_in hp
  have hS : st.mem.readW (st.gpr .rsp + BitVec.ofNat 64 8) 64 = S s := by
    rw [h.rsp, keep_a hp h.frame]; rfl
  have r₅ : InRegions (st.rd ++ st.wr) (S s + BitVec.ofNat 64 32) 8 := by rw [h.rd, h.wr]; exact s_in' hp (by decide)
  have r₆ : InRegions (st.rd ++ st.wr) (S s + BitVec.ofNat 64 40) 8 := by rw [h.rd, h.wr]; exact s_in' hp (by decide)
  have w₅ : InRegions st.wr (S s + BitVec.ofNat 64 32) 8 := by rw [h.wr]; exact s_in hp (by decide)
  have w₆ : InRegions st.wr (S s + BitVec.ofNat 64 40) 8 := by rw [h.wr]; exact s_in hp (by decide)
  have kd := h.kept.data
  have kn := h.kept.n
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at kd kn
  have e15 := and15 (BitVec.ofNat 64 (n s))
  rw [toNat_ofNat_of_lt hn, imm_eq (by decide)] at e15
  have esub : BitVec.ofNat 64 (n s) - BitVec.ofNat 64 (n s % 16) = BitVec.ofNat 64 q := by
    rw [hq]; exact ofNat_sub (Nat.mod_le _ _) hn
  have sep : ∀ a d : Nat, a + 8 ≤ d ∨ d + 8 ≤ a → a + 8 ≤ 2112 → d + 8 ≤ 2112 →
      Mem.Sep (S s + BitVec.ofNat 64 a) (64 / 8) (S s + BitVec.ofNat 64 d) (64 / 8) :=
    fun a d h ha hd => Offset.sep _ h (by omega_using [ha]) (by omega_using [hd])
  have kp : ∀ d, d + 8 ≤ 32 → ∀ v w : BitVec 64,
      ((st.mem.writeW (S s + BitVec.ofNat 64 32) v).writeW (S s + BitVec.ofNat 64 40) w).readW
        (S s + BitVec.ofNat 64 d) 64 = st.mem.readW (S s + BitVec.ofNat 64 d) 64 := fun d h₁ v w => by
    rw [Mem.readW_writeW_sep (sep d 40 (.inl (by omega_using [h₁])) (by omega_using [h₁]) (by decide)) (by decide),
      Mem.readW_writeW_sep (sep d 32 (.inl (by omega_using [h₁])) (by omega_using [h₁]) (by decide)) (by decide)]
  apply WP.of_runBlock
  refine ⟨_, by simp only [rest, argData, argN]; xrun [a₀, hS, r₅, r₆, w₅, w₆, kn, e15, esub, times16_val, kd], ?_⟩
  refine h.slots hp (fun r h1 h2 h3 => by simp [gpr_setReg, gpr_arithFlags, h1, h2, h3]) ?_ ?_ rfl rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := kp 0 (by decide); simp only [BitVec.add_zero] at this; rw [this]; exact h.kept.ctx
    · rw [kp 8 (by decide)]; exact h.kept.rounds
    · rw [kp 16 (by decide)]; exact h.kept.ctr
    · rw [kp 24 (by decide)]; exact h.kept.y
    · rw [Mem.readW_writeW_sep (sep 32 40 (.inl (by decide)) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_self64, BitVec.add_comm]
    · rw [Mem.readW_writeW_self64, hq]; congr 1; omega_using []
  · have c : ∀ d, d + 8 ≤ 48 → (kR' s).Contains (S s + BitVec.ofNat 64 d) (64 / 8) :=
      fun d h₁ => Offset.contains_base _ h₁ (by omega_using [h₁])
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c 32 (by decide))).writeW
      (List.mem_singleton_self _) _ (c 40 (by decide))

end

end VG.Proof.AesGcm.X86_64.Blocks

end

/-! ### `AesGcm.X86_64.AlignedScratch`, which this module and modules that import it used -/

section

/-! # The interleaved working region inside the public scratch buffer -/

@[expose] public section

namespace VG.Proof.AesGcm.X86_64.AlignedScratch
open VG VG.X86_64

def ptr (aligned : Bool) (p : Addr) : Addr :=
  if aligned then (p + 127) &&& (-64) else p + 64

def offset (aligned : Bool) (p : Addr) : Nat :=
  if aligned then 127 - (p.toNat + 127) % 64 else 64

theorem offset_bounds (aligned : Bool) (p : Addr) :
    64 ≤ offset aligned p ∧ offset aligned p ≤ 127 := by
  cases aligned <;> simp only [offset, Bool.false_eq_true, ↓reduceIte]
  · omega_using []
  · have := Nat.mod_lt (p.toNat + 127) (by decide : 0 < 64); omega_using []

theorem mask_nat (x : Addr) : (x &&& (-64)).toNat = x.toNat / 64 * 64 := by
  have h : (BitVec.allOnes 64 <<< 6 : Addr) = -64 := by decide
  rw [← h, ← BitVec.shiftLeft_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  simp only [Nat.reducePow]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  simp only [Nat.reducePow]
  have hx := x.isLt
  have hm := Nat.mod_lt x.toNat (by decide : 0 < 64)
  have hd := Nat.mod_add_div x.toNat 64
  rw [Nat.mod_eq_of_lt (by omega_using [])]

theorem ptr_eq (aligned : Bool) (p : Addr) (hp : p.toNat + 2112 ≤ 2^64) :
    ptr aligned p = p + BitVec.ofNat 64 (offset aligned p) := by
  apply BitVec.eq_of_toNat_eq
  cases aligned with
  | false => rfl
  | true =>
    simp only [ptr, offset, ↓reduceIte, mask_nat,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    have hp' : (p.toNat + 127) % 2^64 = p.toNat + 127 := Nat.mod_eq_of_lt (by omega_using [hp])
    simp only [show (127 : Addr).toNat = 127 from rfl, hp']
    have hm := Nat.mod_lt (p.toNat + 127) (by decide : 0 < 64)
    have hd := Nat.mod_add_div (p.toNat + 127) 64
    rw [Nat.mod_eq_of_lt (show 127 - (p.toNat + 127) % 64 < 2^64 by omega_using [])]
    rw [Nat.mod_eq_of_lt (show p.toNat + (127 - (p.toNat + 127) % 64) < 2^64 by omega_using [hp])]
    omega_using []

end VG.Proof.AesGcm.X86_64.AlignedScratch

end

end

/-!
# AES-GCM on whole blocks, x86-64: the first `16 ⌊n / 16⌋` blocks in one pass

Untrusted: everything here is checked by Lean. After the entry, if there are
at least 16 blocks, `r9` becomes `16 ⌊n / 16⌋` (`split_ok`), which with the
other arguments still in their registers meets what the interleaved loops
need (`spre_of`); their result is `Mid` with `q = 16 ⌊n / 16⌋`
(`mid_of_post`). With fewer, `q = 0` (`stitchE_ok`, `stitchD_ok`); then `rest`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Blocks

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Blocks
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)

/-- The registers the entry leaves as they were. -/
def argRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]

theorem contains_prefix (a : Addr) {k L : Nat} (h : k ≤ L) : (⟨a, L⟩ : Region).Contains a k := by
  simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; exact h

section
variable {aligned : Bool} {M : CtxMode} {s : State} (hp : BP M s)
include hp

omit hp in
/-- `r9 := 16 ⌊r9 / 16⌋`, and `r11` at the powers. -/
theorem split_ok {s₁ : State} (h9 : s₁.gpr .r9 = s.gpr .r9) :
    WP isa (.block (([.mov .rax (.reg .r9), .alu .and .rax (imm 15), .alu .sub .r9 (.reg .rax)] : List Instr) ++
      Blocks.scratchSetup aligned)) s₁ fun s₃ =>
      s₃.gpr .r9 = BitVec.ofNat 64 (n s - n s % 16) ∧ s₃.gpr .r11 = AlignedScratch.ptr aligned (s₁.gpr .r11) ∧
      (∀ r, r ≠ .rax → r ≠ .r9 → r ≠ .r11 → s₃.gpr r = s₁.gpr r) ∧
      s₃.mem = s₁.mem ∧ s₃.rd = s₁.rd ∧ s₃.wr = s₁.wr := by
  have hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
  have e15 := and15 (s.gpr .r9)
  rw [imm_eq (by decide)] at e15
  have esub : s.gpr .r9 - BitVec.ofNat 64 (n s % 16) = BitVec.ofNat 64 (n s - n s % 16) := by
    rw [← ofNat_sub (Nat.mod_le _ _) hn]; simp
  cases aligned <;> apply WP.of_runBlock
  all_goals refine ⟨_, by xrun [Blocks.scratchSetup, h9, e15, esub], ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro r a b c; simp [gpr_setReg, gpr_arithFlags, a, b, c])
    | simp [AlignedScratch.ptr, gpr_setReg, gpr_arithFlags, mem_arithFlags, mem_setReg,
        rd_arithFlags, rd_setReg, wr_arithFlags, wr_setReg]

/-- What the interleaved loops need, from the arguments in their registers
and `r9 = 16 ⌊n / 16⌋`. -/
theorem spre_of {s₃ : State} {q lo : Nat} (h16 : lo ≤ q) (hqn' : q ≤ n s) (h9 : s₃.gpr .r9 = BitVec.ofNat 64 q)
    (hg : ∀ r ∈ argRegs, s₃.gpr r = s.gpr r) (h11 : s₃.gpr .r11 = S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s))) (hrd : s₃.rd = s.rd)
    (hwr : s₃.wr = s.wr) : Gcm.X86_64.Stitch.SPre s₃ lo := by
  have hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
  have hq : (s₃.gpr .r9).toNat = q := by rw [h9, toNat_ofNat_of_lt (by omega_arith)]
  have hqn : 16 * q ≤ n s * 16 := by omega_arith
  have pd : Region.Sub ⟨D s, 16 * q⟩ (dR s) := Region.sub_prefix hqn
  have ps : Region.Sub ⟨S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s)), 1024⟩ (sR s) := Offset.sub_base _ (by have := AlignedScratch.offset_bounds aligned (S s); omega_arith)
  have hws := hp.w_s
  have ts : (S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s))).toNat = (S s).toNat + AlignedScratch.offset aligned (S s) := by
    have ho := AlignedScratch.offset_bounds aligned (S s)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith : AlignedScratch.offset aligned (S s) < 2^64), Nat.mod_eq_of_lt (by omega_arith)]
  have ek : s₃.gpr .rdi = K s := hg _ (by simp [argRegs])
  have er : s₃.gpr .rsi = s.gpr .rsi := hg _ (by simp [argRegs])
  have ec : s₃.gpr .rdx = C s := hg _ (by simp [argRegs])
  have ey : s₃.gpr .rcx = Y s := hg _ (by simp [argRegs])
  have ed : s₃.gpr .r8 = D s := hg _ (by simp [argRegs])
  have wr : s.wr = wR s := hp.wr
  have pk : Region.Sub ⟨K s, 256⟩ (kR M s) := Region.sub_prefix M.ge
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [Gcm.X86_64.Stitch.nr, Gcm.X86_64.Stitch.nb, Gcm.X86_64.Stitch.kp,
    Gcm.X86_64.Stitch.cp, Gcm.X86_64.Stitch.yp, Gcm.X86_64.Stitch.dp, Gcm.X86_64.Stitch.pp,
    Gcm.X86_64.Stitch.kR, Gcm.X86_64.Stitch.cR, Gcm.X86_64.Stitch.yR, Gcm.X86_64.Stitch.dR,
    Gcm.X86_64.Stitch.pR, ek, er, ec, ey, ed, h11, hq, hrd, hwr]
  exacts [hp.rounds, by omega_arith, ⟨kR M s, by rw [hp.rd]; simp, contains_prefix _ M.ge⟩,
    ⟨cR s, by rw [wr]; simp, Region.contains_self _ _⟩, ⟨yR s, by rw [wr]; simp, Region.contains_self _ _⟩,
    ⟨dR s, by rw [wr]; simp, contains_prefix _ hqn⟩, ⟨sR s, by rw [wr]; simp, Offset.contains_base _ (by have := AlignedScratch.offset_bounds aligned (S s); omega_arith) (by have := AlignedScratch.offset_bounds aligned (S s); omega_arith)⟩,
    (hp.k_d.symm.sub_left pd).sub_right pk, hp.c_d.symm.sub_left pd, hp.y_d.symm.sub_left pd,
    (hp.d_s.sub_left pd).sub_right ps, (hp.k_s.symm.sub_left ps).sub_right pk, hp.c_s.symm.sub_left ps,
    hp.y_s.symm.sub_left ps, hp.c_y, hp.k_c.symm.sub_right pk, hp.k_y.symm.sub_right pk,
    by have := hp.w_d; omega_arith, by have := hp.w_k; have := M.ge; omega_arith, by rw [ts]; have := AlignedScratch.offset_bounds aligned (S s); omega_arith]

/-- What the interleaved loops need, for a key context of kind `M`: also its
`M.len` bytes, apart from the data and the working space, and what it holds,
kept by the entry's writes to `scratch`. -/
theorem spreM_of {s₃ : State} {q lo : Nat} (h16 : lo ≤ q) (hqn' : q ≤ n s) (h9 : s₃.gpr .r9 = BitVec.ofNat 64 q)
    (hg : ∀ r ∈ argRegs, s₃.gpr r = s.gpr r) (h11 : s₃.gpr .r11 = S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s))) (hrd : s₃.rd = s.rd)
    (hwr : s₃.wr = s.wr) (hf₃ : Frame [kR' s] s.mem s₃.mem) : Gcm.X86_64.Stitch.SPreM M s₃ lo := by
  have hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
  have hq : (s₃.gpr .r9).toNat = q := by rw [h9, toNat_ofNat_of_lt (by omega_arith)]
  have hqn : 16 * q ≤ n s * 16 := by omega_arith
  have pd : Region.Sub ⟨D s, 16 * q⟩ (dR s) := Region.sub_prefix hqn
  have ps : Region.Sub ⟨S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s)), 1024⟩ (sR s) := Offset.sub_base _ (by have := AlignedScratch.offset_bounds aligned (S s); omega_arith)
  have ek : s₃.gpr .rdi = K s := hg _ (by simp [argRegs])
  refine ⟨spre_of hp h16 hqn' h9 hg h11 hrd hwr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [Gcm.X86_64.Stitch.kp, Gcm.X86_64.Stitch.kMR, Gcm.X86_64.Stitch.dR, Gcm.X86_64.Stitch.pR,
    Gcm.X86_64.Stitch.cR, Gcm.X86_64.Stitch.yR, Gcm.X86_64.Stitch.cp, Gcm.X86_64.Stitch.yp,
    Gcm.X86_64.Stitch.dp, Gcm.X86_64.Stitch.nb, Gcm.X86_64.Stitch.pp, ek, h11, hq, hrd, hwr,
    show s₃.gpr .r8 = D s from hg _ (by simp [argRegs]), show s₃.gpr .rdx = C s from hg _ (by simp [argRegs]),
    show s₃.gpr .rcx = Y s from hg _ (by simp [argRegs])]
  exacts [⟨kR M s, by rw [hp.rd]; simp, Region.contains_self _ _⟩, hp.w_k, hp.k_d.symm.sub_left pd,
    hp.k_s.symm.sub_left ps,
    M.frame hf₃ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hp.k_s.sub_right kR'_sub) hp.w_k hp.ok,
    hp.k_c.symm, hp.k_y.symm]

/-- The hash subkey is apart from `scratch`'s slots. -/
theorem kR'_disj' : (⟨K s + 240, 16⟩ : Region).Disjoint (kR' s) :=
  (hp.k_s.sub_right kR'_sub).sub_left (Offset.sub_base (d := 240) _ (by have := M.ge; have := M.le; omega_arith))

/-- The data from block `q` on, apart from the first `q` blocks and from the
other regions written. -/
theorem rest_disj {q : Nat} (hq : q ≤ n s) :
    ∀ r ∈ [cR s, yR s, (⟨D s, 16 * q⟩ : Region), (⟨S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s)), 1024⟩ : Region)],
      (⟨dq s q, 16 * (n s - q)⟩ : Region).Disjoint r := by
  have hsub : Region.Sub ⟨dq s q, 16 * (n s - q)⟩ (dR s) := Offset.sub_base _ (by omega_arith)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hp.c_d.symm.sub_left hsub
  · exact hp.y_d.symm.sub_left hsub
  · exact Offset.disjoint_base _ (Nat.le_refl _) (by have := hp.w_d; omega_arith)
  · exact (hp.d_s.sub_left hsub).sub_right (Offset.sub_base _ (by have := AlignedScratch.offset_bounds aligned (S s); omega_arith))

/-- `Mid` after the interleaved loops, from what they leave. -/
theorem mid_of_post {s₃ s₄ : State} {q k : Nat} (hqn : q ≤ n s) (h9 : s₃.gpr .r9 = BitVec.ofNat 64 q)
    (hg : ∀ r ∈ argRegs, s₃.gpr r = s.gpr r) (hcs : ∀ r ∈ calleeSaved, s₃.gpr r = s.gpr r)
    (h11 : s₃.gpr .r11 = S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s)))
    (hrd : s₃.rd = s.rd) (hwr : s₃.wr = s.wr) (hkp : Kept s k s₃.mem) (hf₃ : Frame [kR' s] s.mem s₃.mem)
    (data : blocksAt s₄.mem (s₃.gpr .r8) (s₃.gpr .r9).toNat = ctr32 (Gcm.X86_64.Stitch.ciph s₃)
      (blockAt s₃.mem (s₃.gpr .rdx)) (blocksAt s₃.mem (s₃.gpr .r8) (s₃.gpr .r9).toNat))
    (ctr : blockAt s₄.mem (s₃.gpr .rdx) = Nat.repeat inc32 (s₃.gpr .r9).toNat (blockAt s₃.mem (s₃.gpr .rdx)))
    (frame : Frame [Gcm.X86_64.Stitch.cR s₃, Gcm.X86_64.Stitch.yR s₃, Gcm.X86_64.Stitch.dR s₃,
      Gcm.X86_64.Stitch.pR s₃] s₃.mem s₄.mem)
    (gpr : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r9 → r ≠ .r10 → s₄.gpr r = s₃.gpr r)
    (rd : s₄.rd = s₃.rd) (wr : s₄.wr = s₃.wr) {ys : List Block}
    (y : blockAt s₃.mem (K s + 240) = hk s → blockAt s₃.mem (Y s) = y₀ s →
      blocksAt s₃.mem (D s) q = blocksAt s.mem (D s) q →
      blocksAt s₄.mem (D s) q = ctr32 (ciph s) (cb s) (blocksAt s.mem (D s) q) →
      blockAt s₄.mem (Y s) = ghashFrom (hk s) (y₀ s) ys) :
    Mid s q k ys s₄ := by
  have hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
  have hq9 : (s₃.gpr .r9).toNat = q := by rw [h9, toNat_ofNat_of_lt (by omega_arith)]
  have ek : s₃.gpr .rdi = K s := hg _ (by simp [argRegs])
  have er : s₃.gpr .rsi = s.gpr .rsi := hg _ (by simp [argRegs])
  have ec : s₃.gpr .rdx = C s := hg _ (by simp [argRegs])
  have ey : s₃.gpr .rcx = Y s := hg _ (by simp [argRegs])
  have ed : s₃.gpr .r8 = D s := hg _ (by simp [argRegs])
  simp only [Gcm.X86_64.Stitch.cR, Gcm.X86_64.Stitch.yR, Gcm.X86_64.Stitch.dR, Gcm.X86_64.Stitch.pR,
    Gcm.X86_64.Stitch.cp, Gcm.X86_64.Stitch.yp, Gcm.X86_64.Stitch.dp, Gcm.X86_64.Stitch.pp,
    Gcm.X86_64.Stitch.nb, ec, ey, ed, h11, hq9] at frame
  rw [ed, hq9, ec] at data
  rw [ec, hq9] at ctr
  simp only [Gcm.X86_64.Stitch.ciph, Gcm.X86_64.Stitch.sch, Gcm.X86_64.Stitch.nr, Gcm.X86_64.Stitch.kp, ek,
    er] at data
  have kd : ∀ r ∈ [kR' s], (kR M s).Disjoint r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hp.k_s.sub_right kR'_sub
  have hRb : 16 * (R s + 1) ≤ 256 := by rcases hp.rounds with h | h | h <;> simp only [R, h] <;> decide
  have eK : Spec.Aes.bytesAt s₃.mem (K s) (16 * (R s + 1)) = Spec.Aes.bytesAt s.mem (K s) (16 * (R s + 1)) :=
    bytesAt_frame hf₃ (fun r hr => (kd r hr).sub_left (Region.sub_prefix (Nat.le_trans hRb M.ge))) (by omega_arith)
  have eC : blockAt s₃.mem (C s) = cb s := block_kR' hf₃ (kR'_disj hp _ (by simp)).symm
  have pd : Region.Sub ⟨D s, 16 * q⟩ (dR s) := Region.sub_prefix (by omega_arith)
  have eD : blocksAt s₃.mem (D s) q = blocksAt s.mem (D s) q := blocksAt_frame hf₃ (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (kR'_disj hp (dR s) (by simp)).symm.sub_left pd)
    (by have := hp.w_d; omega_arith)
  rw [eK, eC, eD] at data
  rw [eC] at ctr
  have y' := y (block_kR' hf₃ (kR'_disj' hp)) (block_kR' hf₃ (kR'_disj hp _ (by simp)).symm) eD data
  have sk : Region.Disjoint (kR' s) ⟨S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s)), 1024⟩ :=
    Offset.base_disjoint _ (by have := AlignedScratch.offset_bounds aligned (S s); omega_arith) (by have := hp.w_s; have := AlignedScratch.offset_bounds aligned (S s); omega_arith)
  have fk : ∀ r ∈ [cR s, yR s, (⟨D s, 16 * q⟩ : Region), (⟨S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s)), 1024⟩ : Region)],
      (kR' s).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact kR'_disj hp _ (by simp)
    · exact kR'_disj hp _ (by simp)
    · exact (kR'_disj hp (dR s) (by simp)).sub_right pd
    · exact sk
  have fw : Frame (wR s) s.mem s₄.mem := by
    refine (hf₃.sub fun r hr => ?_).trans (frame.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨sR s, by simp, kR'_sub⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨cR s, by simp, fun _ h => h⟩
      · exact ⟨yR s, by simp, fun _ h => h⟩
      · exact ⟨dR s, by simp, pd⟩
      · exact ⟨sR s, by simp, Offset.sub_base _ (by have := AlignedScratch.offset_bounds aligned (S s); omega_arith)⟩
  have hw := hp.w_d
  refine ⟨hqn, ?_, fun r hr => ?_, rd.trans hrd, wr.trans hwr, hkp.frame frame fk, fw, data, ?_, ctr, y'⟩
  · rw [gpr _ (by decide) (by decide) (by decide) (by decide)]; exact hg _ (by simp [argRegs])
  · have hr' : r ≠ .rax ∧ r ≠ .rdx ∧ r ≠ .r9 ∧ r ≠ .r10 := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [gpr r hr'.1 hr'.2.1 hr'.2.2.1 hr'.2.2.2]; exact hcs r hr
  · rw [blocksAt_frame frame (rest_disj hp hqn) (by omega_arith)]
    exact blocksAt_frame hf₃ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (kR'_disj hp (dR s) (by simp)).symm.sub_left (Offset.sub_base _ (by omega_arith))) (by omega_arith)

omit hp in
/-- `cmp r9, 16`. -/
theorem cmp16_ok {s₁ : State} (h9 : s₁.gpr .r9 = s.gpr .r9) :
    WP isa (.block [.alu .cmp .r9 (imm 16)]) s₁ fun s₂ => s₂.gpr = s₁.gpr ∧ s₂.mem = s₁.mem ∧
      s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr ∧ s₂.cf = some (decide (n s < 16)) := by
  have e16 : BitVec.signExtend 64 (BitVec.ofNat 32 16) = 16 := by decide
  apply WP.of_runBlock
  simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags, State.setFlags,
    isa, e16, h9, Option.bind_some, Option.some.injEq, exists_eq_left']
  simp

omit hp in
/-- `cmp r9, smallMin small4`. -/
theorem cmpMin_ok (small4 : Bool) {s₁ : State} (h9 : s₁.gpr .r9 = s.gpr .r9) :
    WP isa (.block [.alu .cmp .r9 (imm (smallMin small4))]) s₁ fun s₂ => s₂.gpr = s₁.gpr ∧ s₂.mem = s₁.mem ∧
      s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr ∧ s₂.cf = some (decide (n s < smallMin small4)) := by
  have e2 : BitVec.signExtend 64 (BitVec.ofNat 32 2) = 2 := by decide
  have e5 : BitVec.signExtend 64 (BitVec.ofNat 32 5) = 5 := by decide
  apply WP.of_runBlock
  cases small4 <;>
  simp only [smallMin, Bool.false_eq_true, ↓reduceIte, imm, runBlock_cons, runStep_some, runBlock_nil, exec,
    execAlu, readSrc, arithFlags, State.setFlags, isa, e2, e5, h9, Option.bind_some, Option.some.injEq,
    exists_eq_left'] <;>
  simp

omit hp in
/-- `test r9, 3`. -/
theorem test3_ok {s₁ : State} (h9 : s₁.gpr .r9 = s.gpr .r9) :
    WP isa (.block [.alu .test .r9 (imm 3)]) s₁ fun s₂ => s₂.gpr = s₁.gpr ∧ s₂.mem = s₁.mem ∧
      s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr ∧ s₂.zf = some (decide (n s % 4 = 0)) := by
  have e3 : BitVec.signExtend 64 (BitVec.ofNat 32 3) = 3 := by decide
  apply WP.of_runBlock
  simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags,
    State.setFlags, isa, e3, h9, Option.bind_some, Option.some.injEq, exists_eq_left']
  simp only [true_and]
  refine Bool.eq_iff_iff.2 ?_
  simp only [beq_iff_eq, decide_eq_true_eq]
  show s.gpr .r9 &&& 3 = 0 ↔ (s.gpr .r9).toNat % 4 = 0
  rw [← BitVec.toNat_inj, BitVec.toNat_and, show (3 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- The interleaved part and `rest`, from the state after the entry, given
what the loops leave (`post`) as `Mid` for the blocks hashed `ys q`. -/
theorem stitch_ok {piece : Prog isa} {Post : State → State → Prop} {ys : Nat → List Block}
    (hys : ys 0 = [])
    (hpiece : ∀ s₃, Gcm.X86_64.Stitch.SPreM M s₃ → Gcm.X86_64.Stitch.nb s₃ % 16 = 0 → WP isa piece s₃ (Post s₃))
    (hpost : ∀ s₃ s₄, s₃.gpr .r9 = BitVec.ofNat 64 (n s - n s % 16) → (∀ r ∈ argRegs, s₃.gpr r = s.gpr r) →
      (∀ r ∈ calleeSaved, s₃.gpr r = s.gpr r) → s₃.gpr .r11 = S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s)) → s₃.rd = s.rd →
      s₃.wr = s.wr →
      Kept s 0 s₃.mem → Frame [kR' s] s.mem s₃.mem → Post s₃ s₄ → Mid s (n s - n s % 16) 0 (ys (n s - n s % 16)) s₄)
    {s₁ : State} (h11 : s₁.gpr .r11 = S s) (hg : ∀ r, r ≠ .r11 → s₁.gpr r = s.gpr r) (hk : Kept s 0 s₁.mem)
    (hf : Frame [kR' s] s.mem s₁.mem) (hrd : s₁.rd = s.rd) (hwr : s₁.wr = s.wr) :
    WP isa (stitchPart piece aligned) s₁ (Mid s (n s - n s % 16) 0 (ys (n s - n s % 16))) := by
  refine WP.seq (WP.mono (cmp16_ok (hg _ (by decide))) fun s₂ ⟨g₂, m₂, rd₂, wr₂, cf₂⟩ => ?_)
  refine WP.ite (decide (n s < 16)) (by simp only [eval, cf₂]) (fun h => ?_) (fun h => ?_)
  · have h0 : n s - n s % 16 = 0 := by simp at h; omega_arith
    rw [h0, hys]
    refine WP.block_nil (mid_entry hp (fun r hr => by rw [g₂]; exact hg r hr) (by rw [m₂]; exact hk)
      (by rw [m₂]; exact hf) (rd₂.trans hrd) (wr₂.trans hwr))
  · have h16 : 16 ≤ n s := by simp at h; omega_arith
    refine WP.seq (WP.mono (split_ok (s := s) (by rw [g₂]; exact hg _ (by decide)))
      fun s₃ ⟨h9, h11₃, g₃, m₃, rd₃, wr₃⟩ => ?_)
    have ga : ∀ r ∈ argRegs, s₃.gpr r = s.gpr r := fun r hr => by
      simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [g₃ r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), g₂,
        hg r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    have gc : ∀ r ∈ calleeSaved, s₃.gpr r = s.gpr r := fun r hr => by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [g₃ r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), g₂,
        hg r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    have g11 : s₃.gpr .r11 = S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s)) := by
      rw [h11₃, g₂, h11]; exact AlignedScratch.ptr_eq aligned (S s) hp.w_s
    have rd₃' : s₃.rd = s.rd := rd₃.trans (rd₂.trans hrd)
    have wr₃' : s₃.wr = s.wr := wr₃.trans (wr₂.trans hwr)
    have hk₃ : Kept s 0 s₃.mem := by rw [m₃, m₂]; exact hk
    have hf₃ : Frame [kR' s] s.mem s₃.mem := by rw [m₃, m₂]; exact hf
    have hm : Gcm.X86_64.Stitch.nb s₃ % 16 = 0 := by
      have hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
      simp only [Gcm.X86_64.Stitch.nb, h9, toNat_ofNat_of_lt (show n s - n s % 16 < 2 ^ 64 by omega_arith)]; omega_arith
    exact WP.mono (hpiece s₃ (spreM_of hp (by omega_arith) (by omega_arith) h9 ga g11 rd₃' wr₃' hf₃) hm) fun s₄ hP =>
      hpost s₃ s₄ h9 ga gc g11 rd₃' wr₃' hk₃ hf₃ hP

/-- Encryption: the blocks hashed are those written. -/
theorem stitchE_ok {enc dec : Prog isa} {wd : Nat} (hS : Gcm.X86_64.Stitch.StitchOkM M enc dec 16 wd) {s₁ : State} (h11 : s₁.gpr .r11 = S s) (hg : ∀ r, r ≠ .r11 → s₁.gpr r = s.gpr r)
    (hk : Kept s 0 s₁.mem) (hf : Frame [kR' s] s.mem s₁.mem) (hrd : s₁.rd = s.rd) (hwr : s₁.wr = s.wr) :
    WP isa (stitchPart enc aligned) s₁
      (Mid s (n s - n s % 16) 0
        (ctr32 (ciph s) (cb s) (blocksAt s.mem (D s) (n s - n s % 16)))) :=
  stitch_ok hp (ys := fun q => ctr32 (ciph s) (cb s) (blocksAt s.mem (D s) q)) rfl
    (fun _ h hm => hS.1 _ h hm)
    (fun s₃ s₄ h9 ga gc g11 rd₃ wr₃ hk₃ hf₃ hP => by
      refine mid_of_post hp (by omega_arith) h9 ga gc g11 rd₃ wr₃ hk₃ hf₃ hP.data hP.ctr hP.frame hP.gpr hP.rd hP.wr
        fun eH eY _ eD => ?_
      have hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
      have hy := hP.y
      simp only [Gcm.X86_64.Stitch.yp, Gcm.X86_64.Stitch.hk, Gcm.X86_64.Stitch.y₀, Gcm.X86_64.Stitch.kp,
        Gcm.X86_64.Stitch.dp, Gcm.X86_64.Stitch.nb, h9, ga _ (by simp [argRegs] : Reg.rcx ∈ argRegs),
        ga _ (by simp [argRegs] : Reg.rdi ∈ argRegs), ga _ (by simp [argRegs] : Reg.r8 ∈ argRegs),
        toNat_ofNat_of_lt (show n s - n s % 16 < 2 ^ 64 by omega_arith)] at hy
      rw [hy, eH, eY, eD])
    h11 hg hk hf hrd hwr

/-- Decryption: the blocks hashed are those read. -/
theorem stitchD_ok {enc dec : Prog isa} {we : Nat} (hS : Gcm.X86_64.Stitch.StitchOkM M enc dec we) {s₁ : State} (h11 : s₁.gpr .r11 = S s) (hg : ∀ r, r ≠ .r11 → s₁.gpr r = s.gpr r)
    (hk : Kept s 0 s₁.mem) (hf : Frame [kR' s] s.mem s₁.mem) (hrd : s₁.rd = s.rd) (hwr : s₁.wr = s.wr) :
    WP isa (stitchPart dec aligned) s₁
      (Mid s (n s - n s % 16) 0
        (blocksAt s.mem (D s) (n s - n s % 16))) :=
  stitch_ok hp (ys := fun q => blocksAt s.mem (D s) q) rfl
    (fun _ h hm => hS.2 _ h hm)
    (fun s₃ s₄ h9 ga gc g11 rd₃ wr₃ hk₃ hf₃ hP => by
      refine mid_of_post hp (by omega_arith) h9 ga gc g11 rd₃ wr₃ hk₃ hf₃ hP.data hP.ctr hP.frame hP.gpr hP.rd hP.wr
        fun eH eY eD _ => ?_
      have hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
      have hy := hP.y
      simp only [Gcm.X86_64.Stitch.yp, Gcm.X86_64.Stitch.hk, Gcm.X86_64.Stitch.y₀, Gcm.X86_64.Stitch.kp,
        Gcm.X86_64.Stitch.dp, Gcm.X86_64.Stitch.nb, h9, ga _ (by simp [argRegs] : Reg.rcx ∈ argRegs),
        ga _ (by simp [argRegs] : Reg.rdi ∈ argRegs), ga _ (by simp [argRegs] : Reg.r8 ∈ argRegs),
        toNat_ofNat_of_lt (show n s - n s % 16 < 2 ^ 64 by omega_arith)] at hy
      rw [hy, eH, eY, eD])
    h11 hg hk hf hrd hwr

end

end VG.Proof.AesGcm.X86_64.Blocks
