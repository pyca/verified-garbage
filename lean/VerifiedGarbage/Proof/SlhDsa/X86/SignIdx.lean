module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignCtx
public import VerifiedGarbage.Proof.SlhDsa.SignTopSpec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.MlKem.Mem

-- separate module: the indices' word arithmetic, which the calls' and the loop's modules share

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `sign`: the indices

Untrusted: everything here is checked by Lean. `idx_tree` (64 bits) and
`idx_leaf` in frame 3's variables 0 and 1, and 2 (`Vars`), from the
big-endian words of the digest after `md` (`parse_ok`, and the
specification's `idxTree_code` and `idxLeaf_code`), and the next layer's
(`next_ok`: `idx_leaf ← idx_tree mod 2^h′`, `idx_tree ← idx_tree ≫ h′`),
with the arithmetic on the words they take (`shift_vals`, `and_mask`,
`next_vals`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Shake (parseIdx nextIdx var)

/-! ## Words -/

/-- A word loaded and byte-reversed is its four bytes, big-endian. -/
theorem bswap_read (m : Mem) (a : Addr) : (bswap (m.readW a 32)).toNat = Spec.Rsa.os2ip (bytesAt m a 4) := by
  show (byteRev32 (m.readW a 32)).toNat = _
  rw [byteRev32_readW]
  simp only [X86_64.SignTop.toNat_append8, bytesAt, List.range, List.range.loop, List.map_cons, List.map_nil,
    Spec.Rsa.os2ip, List.foldl_cons, List.foldl_nil]
  have e2 : a + (1 : BitVec 64) + 1 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have e3 : a + (1 : BitVec 64) + 1 + 1 = a + BitVec.ofNat 64 3 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have e1 : a + (1 : BitVec 64) = a + BitVec.ofNat 64 1 := rfl
  rw [e3, e2, e1, BitVec.add_zero]
  omega_arith

theorem toNat_ushr (x : BitVec 32) (n : Nat) : (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem toNat_mask (x : BitVec 32) {k : Nat} (hk : k ≤ 32) :
    (x &&& BitVec.ofNat 32 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk; have := Nat.two_pow_pos k; omega_arith),
    Nat.and_two_pow_sub_one_eq_mod]

theorem or_disj {x y k : Nat} (hx : x < 2 ^ k) : x ||| y * 2 ^ k = x + y * 2 ^ k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]

/-- `(lo ≫ k) | (hi · 2^(32-k))`, the low word of a 64-bit shift right. -/
theorem shr64_lo (hi lo : BitVec 32) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) :
    (lo >>> k ||| hi * BitVec.ofNat 32 (2 ^ (32 - k))).toNat = lo.toNat / 2 ^ k + hi.toNat % 2 ^ k * 2 ^ (32 - k) := by
  have hp : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega_arith
  have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpk' : 0 < 2 ^ (32 - k) := Nat.two_pow_pos _
  have hm : (hi * BitVec.ofNat 32 (2 ^ (32 - k))).toNat = hi.toNat % 2 ^ k * 2 ^ (32 - k) := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ (32 - k)) (by
      have := Nat.pow_lt_pow_right (show 1 < 2 by decide) (show 32 - k < 32 by omega_arith); omega_arith),
      ← hp, Nat.mul_mod_mul_right]
  rw [BitVec.toNat_or, toNat_ushr, hm]
  apply or_disj
  have := lo.isLt
  rw [Nat.div_lt_iff_lt_mul hpk, Nat.mul_comm, hp]; exact this

/-- `X mod 2^tb`, as its two words. -/
theorem mod_words {X tb : Nat} (h : 32 ≤ tb) :
    X % 2 ^ tb = X / 2 ^ 32 % 2 ^ (tb - 32) * 2 ^ 32 + X % 2 ^ 32 := by
  rw [show tb = 32 + (tb - 32) by omega_arith, Nat.pow_add, Nat.mod_mul, Nat.add_sub_cancel_left, Nat.add_comm,
    Nat.mul_comm]

/-! ## The variables -/

/-- Frame 3's variables 0 and 1 hold the 64-bit `T`, variable 2 `L`. -/
structure Vars (m : Mem) (S : Addr) (T L : Nat) : Prop where
  lt : T < 2 ^ 64
  v0 : m.readW (at' S (Layout.oVar 3 0)) 32 = BitVec.ofNat 32 (T % 2 ^ 32)
  v1 : m.readW (at' S (Layout.oVar 3 1)) 32 = BitVec.ofNat 32 (T / 2 ^ 32)
  v2 : m.readW (at' S (Layout.oVar 3 2)) 32 = BitVec.ofNat 32 L

/-- The variables' 24 bytes. -/
abbrev VARS (S : Addr) : Region := ⟨at' S (Layout.oVar 3 0), 24⟩

theorem Vars.keep {m m' : Mem} {S : Addr} {T L : Nat} (h : Vars m S T L) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (VARS S).Disjoint r) : Vars m' S T L := by
  have k : ∀ i < 3, m'.readW (at' S (Layout.oVar 3 i)) 32 = m.readW (at' S (Layout.oVar 3 i)) 32 := fun i hi =>
    hf.readW (r := ⟨at' S (Layout.oVar 3 i), 4⟩) (Region.contains_self _ _)
      (fun r hr => (hd r hr).sub_left (Offset.sub _ (by simp only [Layout.oVar]; omega_arith)
        (by simp only [Layout.oVar]; omega_arith))) (by decide)
  exact ⟨h.lt, by rw [k 0 (by decide)]; exact h.v0, by rw [k 1 (by decide)]; exact h.v1,
    by rw [k 2 (by decide)]; exact h.v2⟩


/-! ## Parsing the digest -/

/-- The 64-bit shift of `eax:ecx` by `64 - 8·tIL` (8 or 0). -/
theorem mid_ok {tIL : Nat} (h78 : tIL = 7 ∨ tIL = 8) {t : State} {is : List Instr} {Q : State → Prop}
    (k : ∀ t', (∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → t'.gpr r = t.gpr r) → t'.mem = t.mem → t'.rd = t.rd →
      t'.wr = t.wr → (t'.gpr .eax).toNat * 2 ^ 32 + (t'.gpr .ecx).toNat =
        ((t.gpr .eax).toNat * 2 ^ 32 + (t.gpr .ecx).toNat) / 2 ^ (64 - 8 * tIL) → WP isa (.block is) t' Q) :
    WP isa (.block ((if tIL < 8 then
      [.shift .shr .ecx 8, .mov .edx (.reg .eax), .imul3 .edx .edx (BitVec.ofNat 32 (2 ^ 24)), .alu .or .ecx (.reg .edx),
        .shift .shr .eax 8] else []) ++ is)) t Q := by
  rcases h78 with rfl | rfl
  · simp only [show (7 : Nat) < 8 from by decide, ite_true, List.cons_append, List.nil_append]
    refine wp_shr (by decide) fun t₁ u₁ _ => wp_mov fun t₂ u₂ => wp_imul3 fun t₃ u₃ => wp_or fun t₄ u₄ =>
      wp_shr (by decide) fun t₅ u₅ _ => k t₅ (fun r h1 h2 h3 => by
        rw [u₅.other _ h1, u₄.other _ h2, u₃.other _ h3, u₂.other _ h3, u₁.other _ h2]) (by
        rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]) (by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd])
        (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]) ?_
    have ea : t₅.gpr .eax = t.gpr .eax >>> 8 := by
      rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
    have ec : t₅.gpr .ecx = t.gpr .ecx >>> 8 ||| t.gpr .eax * BitVec.ofNat 32 (2 ^ (32 - 8)) := by
      rw [u₅.other _ (by decide), u₄.gpr, u₃.gpr, u₃.other _ (by decide), u₂.gpr, u₂.other _ (by decide), u₁.gpr,
        u₁.other _ (by decide)]
    rw [ea, ec, toNat_ushr, shr64_lo _ _ (by decide)]
    have := (t.gpr .eax).isLt; have := (t.gpr .ecx).isLt
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow]
    omega_arith
  · simp only [show ¬ (8 : Nat) < 8 from by decide, ite_false, List.nil_append]
    exact k t (fun _ _ _ _ => rfl) rfl rfl rfl (by simp)

/-- The words of `X`, `X < 2^64`, as the variables hold `X mod 2^tb`. -/
theorem words_vars {X tb hi lo : Nat} (hX : X < 2 ^ 64) (h32 : 32 ≤ tb) (hl : lo < 2 ^ 32)
    (he : hi * 2 ^ 32 + lo = X) :
    X % 2 ^ tb % 2 ^ 32 = lo ∧ X % 2 ^ tb / 2 ^ 32 = hi % 2 ^ (tb - 32) ∧ X % 2 ^ tb < 2 ^ 64 := by
  have hm := mod_words (X := X) h32
  have hp := Nat.two_pow_pos (tb - 32)
  have hq : X / 2 ^ 32 = hi := by omega_arith
  have hr : X % 2 ^ 32 = lo := by omega_arith
  rw [hq, hr] at hm
  have h1 : hi % 2 ^ (tb - 32) < 2 ^ (tb - 32) := Nat.mod_lt _ hp
  have h2 : X % 2 ^ tb ≤ X := Nat.mod_le _ _
  refine ⟨by rw [hm]; omega_arith, by rw [hm]; omega_arith, by omega_arith⟩

/-- The indices `parseIdx` computes from the memory `m`. -/
def Tc (p : Params) (m : Mem) (S : Addr) : Nat :=
  Spec.Rsa.os2ip (bytesAt m (at' S (Layout.oDigest + p.mdLen)) 8) / 2 ^ (64 - 8 * p.treeIdxLen) %
    2 ^ (p.h - p.h / p.d)
def Lc (p : Params) (m : Mem) (S : Addr) : Nat :=
  Spec.Rsa.os2ip (bytesAt m (at' S (Layout.oDigest + p.mdLen + p.treeIdxLen)) 4) / 2 ^ (32 - 8 * p.leafIdxLen) %
    2 ^ p.hp

theorem os2ip8 (m : Mem) (a : Addr) :
    Spec.Rsa.os2ip (bytesAt m a 8) = Spec.Rsa.os2ip (bytesAt m a 4) * 2 ^ 32 +
      Spec.Rsa.os2ip (bytesAt m (a + BitVec.ofNat 64 4) 4) := by
  rw [show (8 : Nat) = 4 + 4 from rfl, Proof.MlKem.bytesAt_add, X86_64.VerifyTop.os2ip_append,
    Proof.MlKem.bytesAt_length]

set_option linter.unusedSimpArgs false in
/-- `parseIdx`: the indices to frame 3's variables. -/
theorem parse_ok {p : Params} (hP : PF p) {stack : Nat} {s₀ : State} (he : Ent p stack s₀) {s : State}
    (hb : s.gpr .ebx = arg s₀ 7) (hw : ∃ R ∈ s.wr, R = SC s₀) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', (∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      Frame [VARS (SA s₀)] s.mem s'.mem → Vars s'.mem (SA s₀) (Tc p s.mem (SA s₀)) (Lc p s.mem (SA s₀)) →
      WP isa (.block is) s' Q) :
    WP isa (.block (parseIdx p ++ is)) s Q := by
  have vp := hP.par
  have hs : scrLen = 65536 := rfl
  have hD : Layout.oDigest = 30304 := rfl
  have hV : Layout.oVar 3 0 = 2784 := rfl
  have hV1 : Layout.oVar 3 1 = 2792 := rfl
  have hV2 : Layout.oVar 3 2 = 2800 := rfl
  have ti7 := vp.ti7; have ti8 := vp.ti8; have hrd := vp.rd; have hli := vp.li
  have hp9 := vp.hp9; have hp1 := vp.hp1
  have htb := hP.tb; have htb' := vp.tb; have htb'' := vp.tb'
  obtain ⟨R, hR, rfl⟩ := hw
  have win : ∀ {o : Nat}, o + 4 ≤ scrLen → InRegions s.wr (at' (SA s₀) o) 4 := fun h =>
    ⟨SC s₀, hR, Offset.contains_base _ h (by omega_arith)⟩
  have rin : ∀ {o : Nat}, o + 4 ≤ scrLen → InRegions (s.rd ++ s.wr) (at' (SA s₀) o) 4 := fun h => by
    obtain ⟨r, hr, c⟩ := win h; exact ⟨r, List.mem_append_right _ hr, c⟩
  have ea : ∀ {o : Nat}, o < scrLen → addr (arg s₀ 7) o = at' (SA s₀) o := fun h =>
    Proof.MlKem.X86.ea_off (by have := he.nScr; omega_arith)
  simp only [parseIdx, List.cons_append, List.nil_append, List.append_assoc]
  refine wp_ldm hb (by rw [ea (by omega_arith)]; exact rin (by omega_arith)) fun s₁ u₁ => wp_bswap fun s₂ u₂ => ?_
  refine wp_ldm (B := arg s₀ 7) (by rw [u₂.other _ (by decide), u₁.other _ (by decide), hb])
    (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr, ea (by omega_arith)]; exact rin (by omega_arith))
    fun s₃ u₃ => wp_bswap fun s₄ u₄ => ?_
  have m₄ : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have a₄ : (s₄.gpr .eax).toNat = Spec.Rsa.os2ip (bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen)) 4) := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr, ea (by omega_arith), bswap_read]
  have c₄ : (s₄.gpr .ecx).toNat = Spec.Rsa.os2ip (bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen) +
      BitVec.ofNat 64 4) 4) := by
    rw [u₄.gpr, u₃.gpr, u₂.mem, u₁.mem, ea (by omega_arith), bswap_read, at_add]
  refine mid_ok (tIL := p.treeIdxLen) (by omega_arith) fun s₅ g₅ m₅ r₅ w₅ v₅ => ?_
  rw [a₄, c₄, ← os2ip8] at v₅
  have hb₅ : s₅.gpr .ebx = arg s₀ 7 := by
    rw [g₅ _ (by decide) (by decide) (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hb]
  have rw₅ : s₅.wr = s.wr := by rw [w₅, u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  have rd₅ : s₅.rd = s.rd := by rw [r₅, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  refine wp_andi fun s₆ u₆ => wp_stm (B := arg s₀ 7) (by rw [u₆.other _ (by decide), hb₅])
    (by rw [u₆.wr, rw₅, ea (by omega_arith)]; exact win (by omega_arith)) fun s₇ u₇ => ?_
  refine wp_stm (B := arg s₀ 7) (by rw [u₇.gpr, u₆.other _ (by decide), hb₅])
    (by rw [u₇.wr, u₆.wr, rw₅, ea (by omega_arith)]; exact win (by omega_arith)) fun s₈ u₈ => ?_
  refine wp_ldm (B := arg s₀ 7) (by rw [u₈.gpr, u₇.gpr, u₆.other _ (by decide), hb₅])
    (by rw [u₈.rd, u₈.wr, u₇.rd, u₇.wr, u₆.rd, u₆.wr, rd₅, rw₅, ea (by omega_arith)]; exact rin (by omega_arith))
    fun s₉ u₉ => wp_bswap fun s₁₀ u₁₀ => wp_shr (by omega_arith) fun s₁₁ u₁₁ _ => wp_andi fun s₁₂ u₁₂ => ?_
  refine wp_stm (B := arg s₀ 7) (by rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide),
      u₉.other _ (by decide), u₈.gpr, u₇.gpr, u₆.other _ (by decide), hb₅])
    (by rw [u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, rw₅, ea (by omega_arith)]; exact win (by omega_arith))
    fun s₁₃ u₁₃ => ?_
  rw [ea (by omega_arith)] at u₇ u₈ u₁₃ u₉
  -- the memory
  have sep : ∀ {i j : Nat}, i < 3 → j < 3 → i ≠ j →
      Mem.Sep (at' (SA s₀) (Layout.oVar 3 i)) 4 (at' (SA s₀) (Layout.oVar 3 j)) 4 := fun hi hj hij =>
    Offset.sep _ (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars]; omega_arith)
      (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars]; omega_arith)
      (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars]; omega_arith)
  have m₈ : s₈.mem = (s.mem.writeW (at' (SA s₀) (Layout.oVar 3 1)) (s₆.gpr .eax)).writeW
      (at' (SA s₀) (Layout.oVar 3 0)) (s₅.gpr .ecx) := by
    rw [u₈.mem, u₇.mem, u₆.mem, u₇.gpr, u₆.other .ecx (by decide), m₅, m₄]
  have dig : s₉.gpr .eax = s.mem.readW (at' (SA s₀) (Layout.oDigest + p.mdLen + p.treeIdxLen)) 32 := by
    rw [u₉.gpr, m₈, Mem.readW_writeW_sep (Offset.sep _ (by omega_arith) (by omega_arith) (by omega_arith))
      (by decide), Mem.readW_writeW_sep (Offset.sep _ (by omega_arith) (by omega_arith) (by omega_arith))
      (by decide)]
  have m₁₃ : s₁₃.mem = s₈.mem.writeW (at' (SA s₀) (Layout.oVar 3 2)) (s₁₂.gpr .eax) := by
    rw [u₁₃.mem, u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem]
  refine k s₁₃ (fun r h1 h2 h3 => ?_) ?_ ?_ ?_ ?_
  · rw [u₁₃.gpr, u₁₂.other _ h1, u₁₁.other _ h1, u₁₀.other _ h1, u₉.other _ h1, u₈.gpr, u₇.gpr, u₆.other _ h1,
      g₅ _ h1 h2 h3, u₄.other _ h2, u₃.other _ h2, u₂.other _ h1, u₁.other _ h1]
  · rw [u₁₃.rd, u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, rd₅]
  · rw [u₁₃.wr, u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, rw₅]
  · rw [m₁₃, m₈]
    have c : ∀ i < 3, (VARS (SA s₀)).Contains (at' (SA s₀) (Layout.oVar 3 i)) 4 := fun i hi =>
      Offset.contains _ (by simp only [Layout.oVar]; omega_arith) (by simp only [Layout.oVar]; omega_arith)
        (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars]; omega_arith)
    exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c 1 (by decide))).writeW
      (List.mem_singleton_self _) _ (c 0 (by decide))).writeW (List.mem_singleton_self _) _ (c 2 (by decide))
  · -- the values
    have hX : Spec.Rsa.os2ip (bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen)) 8) / 2 ^ (64 - 8 * p.treeIdxLen) <
        2 ^ 64 := by
      have := X86_64.VerifyTop.os2ip_lt (bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen)) 8)
      rw [Proof.MlKem.bytesAt_length] at this
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by simpa using this)
    have hc5 := (s₅.gpr .ecx).isLt
    obtain ⟨w₀, w₁, wlt⟩ := words_vars hX (tb := p.h - p.h / p.d) (by omega_arith) hc5 v₅
    have e6 : (s₆.gpr .eax).toNat = (s₅.gpr .eax).toNat % 2 ^ (p.h - p.h / p.d - 32) := by
      rw [u₆.gpr, toNat_mask _ (by omega_arith)]
    have e12 : (s₁₂.gpr .eax).toNat = Lc p s.mem (SA s₀) := by
      rw [u₁₂.gpr, toNat_mask _ (by omega_arith), u₁₁.gpr, toNat_ushr, u₁₀.gpr, dig, bswap_read]; rfl
    refine ⟨wlt, ?_, ?_, ?_⟩
    · rw [m₁₃, Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), m₈,
        Mem.readW_writeW_self32]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Tc, w₀, Nat.mod_eq_of_lt hc5]
    · rw [m₁₃, Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), m₈,
        Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), Mem.readW_writeW_self32]
      apply BitVec.eq_of_toNat_eq
      have lt1 : (s₅.gpr .eax).toNat % 2 ^ (p.h - p.h / p.d - 32) < 2 ^ 32 := by
        have := Nat.mod_lt (s₅.gpr .eax).toNat (Nat.two_pow_pos (p.h - p.h / p.d - 32))
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show p.h - p.h / p.d - 32 ≤ 32 by omega_arith)
        omega_arith
      rw [BitVec.toNat_ofNat, Tc, w₁, e6, Nat.mod_eq_of_lt lt1]
    · rw [m₁₃, Mem.readW_writeW_self32]
      apply BitVec.eq_of_toNat_eq
      have lt2 : Lc p s.mem (SA s₀) < 2 ^ 32 := by
        have := Nat.mod_lt (Spec.Rsa.os2ip (bytesAt s.mem (at' (SA s₀) (Layout.oDigest + p.mdLen + p.treeIdxLen)) 4) /
          2 ^ (32 - 8 * p.leafIdxLen)) (Nat.two_pow_pos p.hp)
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hp9
        simp only [Lc]; omega_arith
      rw [e12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt2]


/-! ## The next layer's indices -/

theorem next_arith {k T : Nat} (hk : k = 9 ∨ k = 3 ∨ k = 8) (hT : T < 2 ^ 64) :
    T % 2 ^ 32 / 2 ^ k + T / 2 ^ 32 % 2 ^ k * 2 ^ (32 - k) = T / 2 ^ k % 2 ^ 32 ∧
      T / 2 ^ 32 / 2 ^ k = T / 2 ^ k / 2 ^ 32 ∧ T % 2 ^ 32 % 2 ^ k = T % 2 ^ k ∧ T / 2 ^ k < 2 ^ 64 := by
  rcases hk with rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceSub] <;> omega_arith

set_option linter.unusedSimpArgs false in
/-- `nextIdx`: `idx_leaf ← idx_tree mod 2^h′`, `idx_tree ← idx_tree ≫ h′`. -/
theorem next_ok {p : Params} (hP : PF p) {stack : Nat} {s₀ : State} (he : Ent p stack s₀) {s : State}
    (hb : s.gpr .ebx = arg s₀ 7) (hw : SC s₀ ∈ s.wr) {T L : Nat} (hv : Vars s.mem (SA s₀) T L)
    {is : List Instr} {Q : State → Prop}
    (k : ∀ s', (∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      Frame [VARS (SA s₀)] s.mem s'.mem → Vars s'.mem (SA s₀) (T >>> p.hp) (T % 2 ^ p.hp) →
      WP isa (.block is) s' Q) :
    WP isa (.block (nextIdx p ++ is)) s Q := by
  have hp9 := hP.hp9
  have hp1 := hP.par.hp1
  have hs : scrLen = 65536 := rfl
  have hV : Layout.oVar 3 0 = 2784 := rfl
  have hV1 : Layout.oVar 3 1 = 2792 := rfl
  have hV2 : Layout.oVar 3 2 = 2800 := rfl
  have win : ∀ {o : Nat}, o + 4 ≤ scrLen → InRegions s.wr (at' (SA s₀) o) 4 := fun h =>
    ⟨SC s₀, hw, Offset.contains_base _ h (by omega_arith)⟩
  have rin : ∀ {o : Nat}, o + 4 ≤ scrLen → InRegions (s.rd ++ s.wr) (at' (SA s₀) o) 4 := fun h => by
    obtain ⟨r, hr, c⟩ := win h; exact ⟨r, List.mem_append_right _ hr, c⟩
  have ea : ∀ {o : Nat}, o < scrLen → addr (arg s₀ 7) o = at' (SA s₀) o := fun h =>
    Proof.MlKem.X86.ea_off (by have := he.nScr; omega_arith)
  have sep : ∀ {i j : Nat}, i < 3 → j < 3 → i ≠ j →
      Mem.Sep (at' (SA s₀) (Layout.oVar 3 i)) 4 (at' (SA s₀) (Layout.oVar 3 j)) 4 := fun hi hj hij =>
    Offset.sep _ (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars]; omega_arith)
      (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars]; omega_arith)
      (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars]; omega_arith)
  simp only [nextIdx, var, Impl.MlKem.X86.at_, List.cons_append, List.nil_append]
  refine wp_ldm hb (by rw [ea (by omega_arith)]; exact rin (by omega_arith)) fun s₁ u₁ => wp_mov fun s₂ u₂ =>
    wp_andi fun s₃ u₃ => ?_
  have b₃ : s₃.gpr .ebx = arg s₀ 7 := by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb]
  have w₃ : s₃.wr = s.wr := by rw [u₃.wr, u₂.wr, u₁.wr]
  refine wp_stm b₃ (by rw [w₃, ea (by omega_arith)]; exact win (by omega_arith)) fun s₄ u₄ =>
    wp_shr (by omega_arith) fun s₅ u₅ _ => ?_
  refine wp_ldm (B := arg s₀ 7) (by rw [u₅.other _ (by decide), u₄.gpr, b₃])
    (by rw [u₅.rd, u₅.wr, u₄.rd, u₄.wr, u₃.rd, w₃, u₂.rd, u₁.rd, ea (by omega_arith)]; exact rin (by omega_arith))
    fun s₆ u₆ => wp_mov fun s₇ u₇ => wp_imul3 fun s₈ u₈ => wp_or fun s₉ u₉ => ?_
  have b₉ : s₉.gpr .ebx = arg s₀ 7 := by
    rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
      u₅.other _ (by decide), u₄.gpr, b₃]
  have w₉ : s₉.wr = s.wr := by rw [u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, w₃]
  refine wp_stm b₉ (by rw [w₉, ea (by omega_arith)]; exact win (by omega_arith)) fun s₁₀ u₁₀ =>
    wp_shr (by omega_arith) fun s₁₁ u₁₁ _ => ?_
  refine wp_stm (B := arg s₀ 7) (by rw [u₁₁.other _ (by decide), u₁₀.gpr, b₉])
    (by rw [u₁₁.wr, u₁₀.wr, w₉, ea (by omega_arith)]; exact win (by omega_arith)) fun s₁₂ u₁₂ => ?_
  rw [ea (by omega_arith)] at u₁ u₄ u₆ u₁₀ u₁₂
  -- the values
  have lo : s₁.gpr .eax = BitVec.ofNat 32 (T % 2 ^ 32) := by rw [u₁.gpr, hv.v0]
  have m₄ : s₄.mem = s.mem.writeW (at' (SA s₀) (Layout.oVar 3 2)) (s₃.gpr .ecx) := by
    rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hi : s₆.gpr .ecx = BitVec.ofNat 32 (T / 2 ^ 32) := by
    rw [u₆.gpr, u₅.mem, m₄, Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), hv.v1]
  have hlo : (BitVec.ofNat 32 (T % 2 ^ 32)).toNat = T % 2 ^ 32 := toNat_ofNat_lt (Nat.mod_lt _ (by decide))
  have hhi : (BitVec.ofNat 32 (T / 2 ^ 32)).toNat = T / 2 ^ 32 := toNat_ofNat_lt (by have := hv.lt; omega_arith)
  obtain ⟨a₁, a₂, a₃, a₄⟩ := next_arith hP.hp3 hv.lt
  have v₂ : (s₃.gpr .ecx).toNat = T % 2 ^ p.hp := by
    rw [u₃.gpr, toNat_mask _ (by omega_arith), u₂.gpr, lo, hlo, a₃]
  have v₀ : (s₉.gpr .eax).toNat = T / 2 ^ p.hp % 2 ^ 32 := by
    rw [u₉.gpr, u₈.gpr, u₇.gpr, u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr,
      u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), lo, hi, shr64_lo _ _ (by omega_arith), hlo, hhi, a₁]
  have v₁ : (s₁₁.gpr .ecx).toNat = T / 2 ^ p.hp / 2 ^ 32 := by
    rw [u₁₁.gpr, toNat_ushr, u₁₀.gpr, u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), hi,
      hhi, a₂]
  have m₁₂ : s₁₂.mem = ((s.mem.writeW (at' (SA s₀) (Layout.oVar 3 2)) (s₃.gpr .ecx)).writeW
      (at' (SA s₀) (Layout.oVar 3 0)) (s₉.gpr .eax)).writeW (at' (SA s₀) (Layout.oVar 3 1)) (s₁₁.gpr .ecx) := by
    rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, m₄]
  have c : ∀ i < 3, (VARS (SA s₀)).Contains (at' (SA s₀) (Layout.oVar 3 i)) 4 := fun i hi =>
    Offset.contains _ (by simp only [Layout.oVar]; omega_arith) (by simp only [Layout.oVar]; omega_arith)
      (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars]; omega_arith)
  have tlt : ∀ {x : BitVec 32} {n : Nat}, x.toNat = n → x = BitVec.ofNat 32 n := fun h => by
    subst h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  refine k s₁₂ (fun r h1 h2 h3 => ?_) ?_ ?_ ?_ ⟨by rw [Nat.shiftRight_eq_div_pow]; exact a₄, ?_, ?_, ?_⟩
  · rw [u₁₂.gpr, u₁₁.other _ h2, u₁₀.gpr, u₉.other _ h1, u₈.other _ h3, u₇.other _ h3, u₆.other _ h2,
      u₅.other _ h1, u₄.gpr, u₃.other _ h2, u₂.other _ h2, u₁.other _ h1]
  · rw [u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  · rw [u₁₂.wr, u₁₁.wr, u₁₀.wr, w₉]
  · rw [m₁₂]
    exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c 2 (by decide))).writeW
      (List.mem_singleton_self _) _ (c 0 (by decide))).writeW (List.mem_singleton_self _) _ (c 1 (by decide))
  · rw [m₁₂, Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), Mem.readW_writeW_self32,
      Nat.shiftRight_eq_div_pow]
    exact tlt v₀
  · rw [m₁₂, Mem.readW_writeW_self32, Nat.shiftRight_eq_div_pow]
    exact tlt v₁
  · rw [m₁₂, Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide),
      Mem.readW_writeW_sep (sep (by decide) (by decide) (by decide)) (by decide), Mem.readW_writeW_self32]
    exact tlt v₂


/-! ## The lanes' layer and tree addresses -/

set_option linter.unusedSimpArgs false in
/-- The address `layerTree l T`, as its four big-endian fields. -/
theorem layerTree_eq {l T : Nat} (hT : T < 2 ^ 64) :
    Proof.SlhDsa.layerTree l T = toByte l 4 ++ toByte 0 4 ++ toByte (T / 2 ^ 32) 4 ++ toByte (T % 2 ^ 32) 4 := by
  simp only [Proof.SlhDsa.layerTree, toByte, List.range, List.range.loop, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq, and_true, Nat.reduceSub, Nat.zero_sub,
    Nat.reducePow, Nat.pow_zero, Nat.zero_div, true_and]
  repeat' apply And.intro
  all_goals (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega_arith)

/-- The bytes of four fields. -/
theorem bytes16 (m : Mem) (a : Addr) :
    bytesAt m a 16 = bytesAt m a 4 ++ bytesAt m (a + BitVec.ofNat 64 4) 4 ++ bytesAt m (a + BitVec.ofNat 64 8) 4 ++
      bytesAt m (a + BitVec.ofNat 64 12) 4 := by
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add,
    Proof.MlKem.bytesAt_add, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  simp only [List.append_assoc]

/-- One lane's address: the layer (the register `lr`), and the tree `T` of
the variables. -/
theorem lane_ok {p : Params} {stack : Nat} {s₀ : State} (he : Ent p stack s₀) {s : State}
    (hb : s.gpr .ebx = arg s₀ 7) (hw : SC s₀ ∈ s.wr) {T L : Nat} (hv : Vars s.mem (SA s₀) T L) {lr : Reg}
    {o : Nat} (ho : 2808 ≤ o) (ho' : o + 16 ≤ scrLen) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      Frame [⟨at' (SA s₀) o, 16⟩] s.mem s'.mem →
      bytesAt s'.mem (at' (SA s₀) o) 16 = Proof.SlhDsa.layerTree (s.gpr lr).toNat T → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.setFieldR .ebx o lr ++ (Impl.SlhDsa.X86.setField .ebx (o + 4) 0 ++
      (Impl.SlhDsa.X86.setFieldM .ebx (o + 8) .ebx (Layout.oVar 3 1) ++
        (Impl.SlhDsa.X86.setFieldM .ebx (o + 12) .ebx (Layout.oVar 3 0) ++ is))))) s Q := by
  have hs : scrLen = 65536 := rfl
  have hV : Layout.oVar 3 0 = 2784 := rfl
  have hV1 : Layout.oVar 3 1 = 2792 := rfl
  have ea : ∀ {o : Nat}, o < scrLen → addr (arg s₀ 7) o = at' (SA s₀) o := fun h =>
    Proof.MlKem.X86.ea_off (by have := he.nScr; omega_arith)
  have win : ∀ {t : State}, SC s₀ ∈ t.wr → ∀ {o : Nat}, o + 4 ≤ scrLen → InRegions t.wr (at' (SA s₀) o) 4 :=
    fun {_} hw {_} h => ⟨SC s₀, hw, Offset.contains_base _ h (by omega_arith)⟩
  have dv : ∀ {i d : Nat}, i < 2 → o ≤ d → d + 4 ≤ o + 16 →
      Region.Disjoint ⟨at' (SA s₀) (Layout.oVar 3 i), 4⟩ ⟨at' (SA s₀) d, 4⟩ := fun hi h1 h2 =>
    Offset.disjoint _ (.inl (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars]; omega_arith))
      (by simp only [Layout.oVar, Layout.oFrame, Layout.oVars]; omega_arith) (by omega_arith)
  refine setFieldR_ok (r := lr) (by decide) (by rw [hb, ea (by omega_arith)]) (win hw (by omega_arith))
    fun s₁ f₁ => ?_
  refine setField_ok (by decide) (by decide) (by rw [f₁.gpr _ (by decide), hb, ea (by omega_arith)])
    (by rw [f₁.wr]; exact win hw (by omega_arith)) fun s₂ f₂ => ?_
  have b₂ : s₂.gpr .ebx = arg s₀ 7 := by rw [f₂.gpr _ (by decide), f₁.gpr _ (by decide), hb]
  have w₂ : s₂.wr = s.wr := by rw [f₂.wr, f₁.wr]
  have r₂ : s₂.rd = s.rd := by rw [f₂.rd, f₁.rd]
  have vr : ∀ {t : State} {d : Nat}, t.rd = s.rd → t.wr = s.wr → d + 4 ≤ scrLen →
      InRegions (t.rd ++ t.wr) (at' (SA s₀) d) 4 := fun hr hw' h => by
    obtain ⟨r, hr', c⟩ := win (t := s) hw h; rw [hr, hw']; exact ⟨r, List.mem_append_right _ hr', c⟩
  refine setFieldM_ok (by decide) (by rw [b₂, ea (by omega_arith)]) (by rw [w₂]; exact win hw (by omega_arith))
    (by rw [b₂, ea (by omega_arith)]; exact vr r₂ w₂ (by omega_arith)) fun s₃ f₃ => ?_
  have b₃ : s₃.gpr .ebx = arg s₀ 7 := by rw [f₃.gpr _ (by decide), b₂]
  refine setFieldM_ok (by decide) (by rw [b₃, ea (by omega_arith)]) (by rw [f₃.wr, w₂]; exact win hw (by omega_arith))
    (by rw [b₃, ea (by omega_arith)]; exact vr (by rw [f₃.rd, r₂]) (by rw [f₃.wr, w₂]) (by omega_arith))
    fun s₄ f₄ => ?_
  -- the variables, through the first stores
  have v₁ : s₂.mem.readW (at' (SA s₀) (Layout.oVar 3 1)) 32 = BitVec.ofNat 32 (T / 2 ^ 32) := by
    rw [readW_frame f₂.frame fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dv (by decide) (by omega_arith) (by omega_arith),
      readW_frame f₁.frame fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dv (by decide) (by omega_arith) (by omega_arith),
      hv.v1]
  have v₀ : s₃.mem.readW (at' (SA s₀) (Layout.oVar 3 0)) 32 = BitVec.ofNat 32 (T % 2 ^ 32) := by
    rw [readW_frame f₃.frame fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dv (by decide) (by omega_arith) (by omega_arith),
      readW_frame f₂.frame fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dv (by decide) (by omega_arith) (by omega_arith),
      readW_frame f₁.frame fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dv (by decide) (by omega_arith) (by omega_arith),
      hv.v0]
  rw [b₂, ea (by omega_arith), v₁, toNat_ofNat_lt (by have := hv.lt; omega_arith)] at f₃
  rw [b₃, ea (by omega_arith), v₀, toNat_ofNat_lt (Nat.mod_lt _ (by decide))] at f₄
  have dd : ∀ {d e : Nat}, o ≤ d → d + 4 ≤ e → e + 4 ≤ o + 16 →
      Region.Disjoint ⟨at' (SA s₀) d, 4⟩ ⟨at' (SA s₀) e, 4⟩ := fun h1 h2 h3 =>
    Offset.disjoint _ (.inl h2) (by omega_arith) (by omega_arith)
  have keep : ∀ {d : Nat} {t t' : State} {e : Nat} , o ≤ d → (d + 4 ≤ e ∨ e + 4 ≤ d) → o ≤ e → e + 4 ≤ o + 16 →
      d + 4 ≤ o + 16 → Frame [⟨at' (SA s₀) e, 4⟩] t.mem t'.mem →
      bytesAt t'.mem (at' (SA s₀) d) 4 = bytesAt t.mem (at' (SA s₀) d) 4 := fun h1 h2 h3 h4 h5 fr =>
    bytesAt_frame fr (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint _ h2 (by omega_arith) (by omega_arith)) (by omega_arith)
  refine k s₄ (fun r h => by rw [f₄.gpr r h, f₃.gpr r h, f₂.gpr r h, f₁.gpr r h]) (by rw [f₄.rd, f₃.rd, r₂])
    (by rw [f₄.wr, f₃.wr, w₂]) ?_ ?_
  · have sub : ∀ d, o ≤ d → d + 4 ≤ o + 16 → ∀ r ∈ [(⟨at' (SA s₀) d, 4⟩ : Region)],
        ∃ R ∈ [(⟨at' (SA s₀) o, 16⟩ : Region)], Region.Sub r R := fun d h1 h2 r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub _ h1 h2⟩
    exact (((f₁.frame.sub (sub o (by omega_arith) (by omega_arith))).trans
      (f₂.frame.sub (sub (o + 4) (by omega_arith) (by omega_arith)))).trans
      (f₃.frame.sub (sub (o + 8) (by omega_arith) (by omega_arith)))).trans
      (f₄.frame.sub (sub (o + 12) (by omega_arith) (by omega_arith)))
  · rw [layerTree_eq (by have := hv.lt; exact this), bytes16, ← at_add, ← at_add, ← at_add,
      keep (d := o) (by omega_arith) (.inl (by omega_arith)) (by omega_arith) (by omega_arith) (by omega_arith) f₄.frame,
      keep (d := o) (by omega_arith) (.inl (by omega_arith)) (by omega_arith) (by omega_arith) (by omega_arith) f₃.frame,
      keep (d := o) (by omega_arith) (.inl (by omega_arith)) (by omega_arith) (by omega_arith) (by omega_arith) f₂.frame,
      f₁.bytes,
      keep (d := o + 4) (by omega_arith) (.inl (by omega_arith)) (by omega_arith) (by omega_arith) (by omega_arith)
        f₄.frame,
      keep (d := o + 4) (by omega_arith) (.inl (by omega_arith)) (by omega_arith) (by omega_arith) (by omega_arith)
        f₃.frame, f₂.bytes,
      keep (d := o + 8) (by omega_arith) (.inl (by omega_arith)) (by omega_arith) (by omega_arith) (by omega_arith)
        f₄.frame, f₃.bytes, f₄.bytes]


theorem rangeFlat_wp {f : Nat → List Instr} {P : Nat → State → Prop} :
    ∀ (K : Nat) {s : State}, P 0 s → (∀ j < K, ∀ t, P j t → WP isa (.block (f j)) t (P (j + 1))) →
      WP isa (.block ((List.range K).flatMap f)) s (P K)
  | 0, _, h0, _ => WP.block_nil h0
  | K + 1, _, h0, hs => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact WP.block_append (WP.mono (rangeFlat_wp K h0 fun j hj => hs j (by omega_using [hj]))
      fun t ht => hs K (by omega_using []) t ht)

/-- Every lane's 16 bytes of address, after its `PK.seed`. -/
def adrsO (n : Nat) : List (Nat × Nat) :=
  (List.range 4).flatMap fun k => [(Layout.laneA k + n, 16), (Layout.laneB k + n, 16)]

abbrev ADRS (n : Nat) (S : Addr) : List Region := (adrsO n).map fun q => ⟨at' S q.1, q.2⟩

theorem adrs_memA {n : Nat} {S : Addr} {j : Nat} (hj : j < 4) :
    (⟨at' S (Layout.laneA j + n), 16⟩ : Region) ∈ ADRS n S :=
  List.mem_map.2 ⟨(Layout.laneA j + n, 16), List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by simp⟩, rfl⟩

theorem adrs_memB {n : Nat} {S : Addr} {j : Nat} (hj : j < 4) :
    (⟨at' S (Layout.laneB j + n), 16⟩ : Region) ∈ ADRS n S :=
  List.mem_map.2 ⟨(Layout.laneB j + n, 16), List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by simp⟩, rfl⟩

theorem adrs_free {p : Params} (hP : PF p) {stack : Nat} {s₀ : State} :
    ∀ r ∈ ADRS p.n (SA s₀), Free p stack s₀ r := by
  have h : ∀ q ∈ adrsO p.n, FreeO p.n q.1 q.2 := by rcases hP.n with h | h <;> rw [h] <;> decide
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  exact free_off hP.n32 (h q hq)

set_option linter.unusedSimpArgs false in
/-- Every lane's address: the layer (the register `lr`), and the tree `T` of
the variables. -/
theorem lanes_ok {p : Params} (hP : PF p) {stack : Nat} {s₀ : State} (he : Ent p stack s₀) {s : State}
    (hb : s.gpr .ebx = arg s₀ 7) (hw : SC s₀ ∈ s.wr) {T L : Nat} (hv : Vars s.mem (SA s₀) T L) {lr : Reg}
    (hlr : lr ≠ .eax) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      Frame (ADRS p.n (SA s₀)) s.mem s'.mem →
      (∀ k < 4, bytesAt s'.mem (at' (SA s₀) (Layout.laneA k + p.n)) 16 = Proof.SlhDsa.layerTree (s.gpr lr).toNat T ∧
        bytesAt s'.mem (at' (SA s₀) (Layout.laneB k + p.n)) 16 = Proof.SlhDsa.layerTree (s.gpr lr).toNat T) →
      WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.Shake.treeLanes p lr ++ is)) s Q := by
  have hn := hP.n32
  have hs : scrLen = 65536 := rfl
  have hLA : ∀ j, Layout.laneA j = 3296 + 128 * j := fun _ => rfl
  have hLB : ∀ j, Layout.laneB j = 3808 + 2208 * j := fun _ => rfl
  have hV : Layout.oVar 3 0 = 2784 := rfl
  have hO : Layout.oA = 3296 := rfl
  have hN : Layout.oN = 12640 := rfl
  have hA : ∀ j < 4, 2808 ≤ Layout.laneA j + p.n ∧ Layout.laneA j + p.n + 16 ≤ scrLen ∧
      Region.Sub ⟨at' (SA s₀) (Layout.laneA j + p.n), 16⟩ (LANES s₀) := fun j hj =>
    ⟨by simp only [hLA, hLB, hV, hO, hN]; omega_arith, by
      simp only [hLA, hLB, hV, hO, hN]; omega_arith,
      Offset.sub _ (by simp only [hLA, hLB, hV, hO, hN]; omega_arith)
        (by simp only [hLA, hLB, hV, hO, hN]; omega_arith)⟩
  have hB : ∀ j < 4, 2808 ≤ Layout.laneB j + p.n ∧ Layout.laneB j + p.n + 16 ≤ scrLen ∧
      Region.Sub ⟨at' (SA s₀) (Layout.laneB j + p.n), 16⟩ (LANES s₀) := fun j hj =>
    ⟨by simp only [hLA, hLB, hV, hO, hN]; omega_arith, by
      simp only [hLA, hLB, hV, hO, hN]; omega_arith,
      Offset.sub _ (by simp only [hLA, hLB, hV, hO, hN]; omega_arith)
        (by simp only [hLA, hLB, hV, hO, hN]; omega_arith)⟩
  have dL : (LANES s₀).Disjoint (VARS (SA s₀)) := Offset.disjoint _ (.inr (by
    simp only [hLA, hLB, hV, hO, hN]; omega_arith)) (by
      simp only [hLA, hLB, hV, hO, hN]; omega_arith) (by
      simp only [hLA, hLB, hV, hO, hN]; omega_arith)
  -- two lanes' regions apart
  have dd : ∀ {a b : Nat}, (a + 16 ≤ b ∨ b + 16 ≤ a) → a + 16 ≤ scrLen → b + 16 ≤ scrLen →
      Region.Disjoint ⟨at' (SA s₀) a, 16⟩ ⟨at' (SA s₀) b, 16⟩ := fun h h1 h2 =>
    Offset.disjoint _ h (by omega_arith) (by omega_arith)
  rw [WP.block_append_iff]
  refine WP.mono (rangeFlat_wp (P := fun j (t : State) => (∀ r, r ≠ .eax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧
      t.wr = s.wr ∧ Frame (ADRS p.n (SA s₀)) s.mem t.mem ∧
      ∀ k' < j, bytesAt t.mem (at' (SA s₀) (Layout.laneA k' + p.n)) 16 = Proof.SlhDsa.layerTree (s.gpr lr).toNat T ∧
        bytesAt t.mem (at' (SA s₀) (Layout.laneB k' + p.n)) 16 = Proof.SlhDsa.layerTree (s.gpr lr).toNat T)
    4 ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun j hj t ⟨g, r, w, fr, hl⟩ => ?_))
    fun t ⟨g, r, w, fr, hl⟩ => k t g r w fr hl
  have adL : ∀ r ∈ ADRS p.n (SA s₀), Region.Sub r (LANES s₀) := fun r hr => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    simp only [adrsO, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨k, hk, rfl | rfl⟩ := hq
    · exact (hA k hk).2.2
    · exact (hB k hk).2.2
  have vt : Vars t.mem (SA s₀) T L := hv.keep fr fun r hr => (dL.sub_left (adL r hr)).symm
  obtain ⟨a₁, a₂, a₃⟩ := hA j hj
  obtain ⟨b₁, b₂, b₃⟩ := hB j hj
  have e : (List.range 2).flatMap (fun b =>
      let o := (if b = 0 then Layout.laneA j else Layout.laneB j) + (Impl.SlhDsa.X86.Shake.layout p).adrsOff
      Impl.SlhDsa.X86.setFieldR .ebx o lr ++ (Impl.SlhDsa.X86.setField .ebx (o + 4) 0 ++
        (Impl.SlhDsa.X86.setFieldM .ebx (o + 8) .ebx (Layout.oVar 3 1) ++
          Impl.SlhDsa.X86.setFieldM .ebx (o + 12) .ebx (Layout.oVar 3 0)))) =
      Impl.SlhDsa.X86.setFieldR .ebx (Layout.laneA j + p.n) lr ++
        (Impl.SlhDsa.X86.setField .ebx (Layout.laneA j + p.n + 4) 0 ++
        (Impl.SlhDsa.X86.setFieldM .ebx (Layout.laneA j + p.n + 8) .ebx (Layout.oVar 3 1) ++
          (Impl.SlhDsa.X86.setFieldM .ebx (Layout.laneA j + p.n + 12) .ebx (Layout.oVar 3 0) ++
            (Impl.SlhDsa.X86.setFieldR .ebx (Layout.laneB j + p.n) lr ++
              (Impl.SlhDsa.X86.setField .ebx (Layout.laneB j + p.n + 4) 0 ++
              (Impl.SlhDsa.X86.setFieldM .ebx (Layout.laneB j + p.n + 8) .ebx (Layout.oVar 3 1) ++
                (Impl.SlhDsa.X86.setFieldM .ebx (Layout.laneB j + p.n + 12) .ebx (Layout.oVar 3 0) ++ []))))))) := by
    simp only [List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.append_nil, ite_true,
      show (1 : Nat) ≠ 0 by decide, ite_false, List.append_assoc]
    rfl
  show WP isa (.block ((List.range 2).flatMap _)) t _
  rw [e]
  refine lane_ok he (by rw [g _ (by decide), hb]) (by rw [w]; exact hw) vt a₁ a₂ fun t₁ g₁ r₁ w₁ f₁ l₁ => ?_
  have vt₁ : Vars t₁.mem (SA s₀) T L := vt.keep f₁ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (dL.sub_left a₃).symm
  refine lane_ok he (by rw [g₁ _ (by decide), g _ (by decide), hb]) (by rw [w₁, w]; exact hw) vt₁ b₁ b₂
    fun t₂ g₂ r₂ w₂ f₂ l₂ => WP.block_nil ⟨fun q hq => by rw [g₂ q hq, g₁ q hq, g q hq], by rw [r₂, r₁, r],
      by rw [w₂, w₁, w], fr.trans ((f₁.sub fun q hq => ?_).trans (f₂.sub fun q hq => ?_)), fun k' hk' => ?_⟩
  · simp only [List.mem_singleton] at hq; subst hq; exact ⟨_, adrs_memA hj, fun _ h => h⟩
  · simp only [List.mem_singleton] at hq; subst hq; exact ⟨_, adrs_memB hj, fun _ h => h⟩
  have lv : (t₁.gpr lr).toNat = (s.gpr lr).toNat := by rw [g₁ _ hlr, g _ hlr]
  have lv' : (t.gpr lr).toNat = (s.gpr lr).toNat := by rw [g _ hlr]
  rw [lv] at l₂
  rw [lv'] at l₁
  have dAB : Region.Disjoint ⟨at' (SA s₀) (Layout.laneA j + p.n), 16⟩ ⟨at' (SA s₀) (Layout.laneB j + p.n), 16⟩ :=
    dd (.inl (by simp only [hLA, hLB, hV, hO, hN]; omega_arith)) a₂ b₂
  by_cases e' : k' = j
  · subst e'
    exact ⟨by rw [bytesAt_frame f₂ (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact dAB)
      (by omega_arith)]; exact l₁, l₂⟩
  · obtain ⟨h1, h2⟩ := hl k' (by omega_arith)
    obtain ⟨c₁, c₂, -⟩ := hA k' (by omega_arith)
    obtain ⟨d₁, d₂, -⟩ := hB k' (by omega_arith)
    have nA : ∀ {x : Nat}, x + 16 ≤ scrLen → (x = Layout.laneA j + p.n ∨ x = Layout.laneB j + p.n) →
        Region.Disjoint ⟨at' (SA s₀) (Layout.laneA k' + p.n), 16⟩ ⟨at' (SA s₀) x, 16⟩ := fun hx h => by
      rcases h with rfl | rfl
      · exact dd (by simp only [hLA, hLB, hV, hO, hN]; omega_arith) c₂ hx
      · exact dd (by simp only [hLA, hLB, hV, hO, hN]; omega_arith) c₂ hx
    have nB : ∀ {x : Nat}, x + 16 ≤ scrLen → (x = Layout.laneA j + p.n ∨ x = Layout.laneB j + p.n) →
        Region.Disjoint ⟨at' (SA s₀) (Layout.laneB k' + p.n), 16⟩ ⟨at' (SA s₀) x, 16⟩ := fun hx h => by
      rcases h with rfl | rfl
      · exact dd (by simp only [hLA, hLB, hV, hO, hN]; omega_arith) d₂ hx
      · exact dd (by simp only [hLA, hLB, hV, hO, hN]; omega_arith) d₂ hx
    refine ⟨?_, ?_⟩
    · rw [bytesAt_frame f₂ (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact nA b₂ (.inr rfl))
        (by omega_arith), bytesAt_frame f₁ (fun q hq => by
          simp only [List.mem_singleton] at hq; subst hq; exact nA a₂ (.inl rfl)) (by omega_arith)]
      exact h1
    · rw [bytesAt_frame f₂ (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact nB b₂ (.inr rfl))
        (by omega_arith), bytesAt_frame f₁ (fun q hq => by
          simp only [List.mem_singleton] at hq; subst hq; exact nB a₂ (.inl rfl)) (by omega_arith)]
      exact h2


/-! ## The indices of the specification -/

theorem bytesAt_take8 (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  have e := Proof.MlKem.bytesAt_add m a k (L - k)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, List.take_left' (Proof.MlKem.bytesAt_length _ _ _)]

theorem bytesAt_dropTake (m : Mem) (a : Addr) {d k L : Nat} (h : d + k ≤ L) :
    ((bytesAt m a L).drop d).take k = bytesAt m (a + BitVec.ofNat 64 d) k := by
  have e := Proof.MlKem.bytesAt_add m a d (L - d)
  rw [Nat.add_sub_cancel' (by omega)] at e
  rw [e, List.drop_left' (Proof.MlKem.bytesAt_length _ _ _), bytesAt_take8 _ _ (by omega)]

/-- `idx_tree` of the digest at `oDigest`. -/
theorem tc_eq {p : Params} (hP : PF p) {m : Mem} {S : Addr} {D : List Byte}
    (hD : bytesAt m (at' S Layout.oDigest) p.m = D) : Tc p m S = (splitDigest p D).2.1 := by
  have hm := hP.mdl
  rw [X86_64.SignTop.idxTree_code hP.par (W := bytesAt m (at' S (Layout.oDigest + p.mdLen)) 8)
    (Proof.MlKem.bytesAt_length _ _ _) (by
      rw [← hD, bytesAt_dropTake _ _ (by omega), ← at_add, bytesAt_take8 _ _ hP.ti])]
  rw [Tc, hP.par.tb']

/-- `idx_leaf` of the digest at `oDigest`. -/
theorem lc_eq {p : Params} (hP : PF p) {m : Mem} {S : Addr} {D : List Byte}
    (hD : bytesAt m (at' S Layout.oDigest) p.m = D) : Lc p m S = (splitDigest p D).2.2 := by
  have hm := hP.mdl
  have hl := hP.li
  have e := X86_64.VerifyTop.os2ip_take (bytesAt m (at' S (Layout.oDigest + p.mdLen + p.treeIdxLen)) 4) p.leafIdxLen
  rw [Proof.MlKem.bytesAt_length, bytesAt_take8 _ _ hl] at e
  rw [Lc, show 2 ^ (32 - 8 * p.leafIdxLen) = 256 ^ (4 - p.leafIdxLen) by
    rw [show 32 - 8 * p.leafIdxLen = 8 * (4 - p.leafIdxLen) by omega, Nat.pow_mul], e]
  simp only [splitDigest, X86_64.VerifyTop.toInt_eq, hP.par.hd, List.take_take, Nat.min_self]
  rw [← hD, bytesAt_dropTake _ _ (by omega), ← at_add, Nat.add_assoc]

end VG.Proof.SlhDsa.X86.Sign
