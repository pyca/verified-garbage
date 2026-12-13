module

public import VerifiedGarbage.Proof.P384.X86_64.PairsFn
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
public import VerifiedGarbage.Impl.P384.X86_64.PairComb
public import VerifiedGarbage.Proof.Weierstrass.Comb
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombHJ
import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelect
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombLay

-- separate module: the selection by columns, which builds alongside the products' proofs (`PairsFn`, `PairProg`)

/-!
# P-384's selection by columns, on x86-64: what its units leave

A unit (`unitStep`) masks two entries' words of each of the 12 columns, the two quadwords of a
16-byte load, by `pcmpeqd` of the counter, entries `2u + 1` and `2u + 2` in its quadwords
(`ctrv u`), with the index in every doubleword. From the counter `ctrv 0` and the column
pointer at a comb's table, after `u` units, quadword `l` of accumulator `q` holds what it held,
or'd with word `q` of entry `i - 1` if that entry is in that quadword of a unit run (`SelV`):
after 16 units from cleared accumulators, entry `i - 1` for `1 ≤ i ≤ 32`; for `i = 0` the
accumulators are kept.
-/

@[expose] public section

namespace VG.Proof.P384.X86_64.Pairs

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.P384.X86_64.Pairs VG.Proof.Mont.X86_64 VG.Proof.Mont
open VG.Proof.Weierstrass.X86_64 (imm32_eq dword_movq selSetupG_ok hdigit_ok countLoop_ok)
open VG.Impl.Weierstrass.X86_64 (TCombCfg)
open VG.Proof.Weierstrass.X86_64 (TblMem wordsVal_wordOf)
open VG.Proof.Weierstrass (hIdx hIdx_lt Region.contains_off)
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans)
open VG.X86_64.StraightY (qword_or qword_and qword_app)

/-- `x` in every doubleword. -/
abbrev bc32 (x : BitVec 32) : BitVec 128 := ofDwords x x x x

/-- The counter after `u` units: entries `2u + 1` and `2u + 2`, each in both doublewords of a
quadword. -/
def ctrv (u : Nat) : BitVec 128 :=
  ofDwords (BitVec.ofNat 32 (2 * u + 1)) (BitVec.ofNat 32 (2 * u + 1)) (BitVec.ofNat 32 (2 * u + 2))
    (BitVec.ofNat 32 (2 * u + 2))

/-- All ones if `b`. -/
abbrev m64 (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0

theorem ofNat32_add (a b : Nat) : BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem ctrv_succ (u : Nat) : XBinOp.eval .paddd (ctrv u) (bc32 (BitVec.ofNat 32 2)) = ctrv (u + 1) := by
  simp only [XBinOp.eval, ctrv, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3, ofNat32_add]
  rw [show 2 * u + 1 + 2 = 2 * (u + 1) + 1 by omega, show 2 * u + 2 + 2 = 2 * (u + 1) + 2 by omega]

theorem ofNat32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a = BitVec.ofNat 32 b) ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem qword_dd (a b c d : BitVec 32) : qword (ofDwords a b c d) 0 = b ++ a ∧ qword (ofDwords a b c d) 1 = d ++ c := by
  constructor <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [qword, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hi,
      Bool.true_and]
    split <;> split <;> (try split) <;> (try split) <;> first | (exfalso; omega) | exact congrArg _ (by omega)

theorem m32_app (p : Prop) [Decidable p] :
    ((if p then (0xFFFFFFFF : BitVec 32) else 0) ++ (if p then (0xFFFFFFFF : BitVec 32) else 0)) = m64 (decide p) := by
  by_cases h : p <;> simp only [h, ↓reduceIte, decide_true, decide_false] <;> decide

/-- The masks of a unit: quadword `l` all ones exactly for entry `2u + 1 + l = i`. -/
theorem qword_mask {u i : Nat} (hu : 2 * u + 2 < 2 ^ 32) (hi : i < 2 ^ 32) {l : Nat} (hl : l < 2) :
    qword (XBinOp.eval .pcmpeqd (ctrv u) (bc32 (BitVec.ofNat 32 i))) l = m64 (decide (2 * u + 1 + l = i)) := by
  simp only [XBinOp.eval, ctrv, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
  · rw [(qword_dd _ _ _ _).1, m32_app]
    exact congrArg m64 (decide_eq_decide.mpr ((ofNat32_inj (by omega) hi).trans (by omega)))
  · rw [(qword_dd _ _ _ _).2, m32_app]
    exact congrArg m64 (decide_eq_decide.mpr ((ofNat32_inj (by omega) hi).trans (by omega)))

/-- Quadword `l` of a 16-byte load. -/
theorem qword_load (m : Mem) (a : Addr) {l : Nat} (hl : l < 2) :
    qword (m.readW a 128) l = m.readW (a + BitVec.ofNat 64 (8 * l)) 64 := by
  unfold qword
  rw [show 64 * l = 8 * (8 * l) by omega]
  exact readW_extract m a (k := 8 * l) (n := 8) (by omega)

/-- What the accumulators hold after `u` units of the selection of entry `i - 1` of the table at
`B`, from `ini`. -/
def accW (m₀ : Mem) (B : Addr) (i : Nat) (ini : Nat → Nat → BitVec 64) (u q l : Nat) : BitVec 64 :=
  ini q l ||| (if 1 ≤ i ∧ (i - 1) % 2 = l ∧ (i - 1) / 2 < u then
    m₀.readW (B + BitVec.ofNat 64 (8 * (i - 1) + 256 * q)) 64 else 0)

/-- The selection after `u` units from `B`. -/
structure SelV (m₀ : Mem) (B : Addr) (i : Nat) (ini : Nat → Nat → BitVec 64) (u : Nat) (σ : Sel) : Prop where
  ctr : σ.ctr = ctrv u
  colp : σ.colp = B + BitVec.ofNat 64 (16 * u)
  acc : ∀ q < 12, ∀ l < 2, qword (σ.acc q) l = accW m₀ B i ini u q l

theorem bv_add_ofNat (B : Addr) (a b : Nat) : B + BitVec.ofNat 64 a + BitVec.ofNat 64 b = B + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem por_eval (a b : BitVec 128) : XBinOp.eval .por a b = a ||| b := rfl
theorem pand_eval (a b : BitVec 128) : XBinOp.eval .pand a b = a &&& b := rfl

/-- A unit. -/
theorem SelV.step {m₀ : Mem} {B : Addr} {i : Nat} {ini : Nat → Nat → BitVec 64} {u : Nat} {σ : Sel}
    (h : SelV m₀ B i ini u σ) (hu : 2 * u + 2 < 2 ^ 32) (hi : i < 2 ^ 32) :
    SelV m₀ B i ini (u + 1) (unitStep m₀ (bc32 (BitVec.ofNat 32 i)) (bc32 (BitVec.ofNat 32 2)) σ) := by
  refine ⟨by simp only [unitStep, h.ctr, ctrv_succ], by
    simp only [unitStep, h.colp]; rw [BitVec.add_assoc, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, Nat.mul_succ], fun q hq l hl => ?_⟩
  simp only [unitStep, hq, ↓reduceIte, por_eval, pand_eval, qword_or, qword_and, h.acc q hq l hl, h.ctr,
    qword_mask hu hi hl, h.colp, qword_load _ _ hl, bv_add_ofNat]
  unfold accW
  by_cases e : 2 * u + 1 + l = i
  · have c1 : 1 ≤ i ∧ (i - 1) % 2 = l ∧ (i - 1) / 2 < u + 1 := by omega
    have c2 : ¬ (1 ≤ i ∧ (i - 1) % 2 = l ∧ (i - 1) / 2 < u) := by omega
    rw [ite_eq_right c2, ite_eq_left c1, decide_eq_true e, show m64 true = BitVec.allOnes 64 from rfl,
      BitVec.and_allOnes, show 16 * u + 256 * q + 8 * l = 8 * (i - 1) + 256 * q by omega]
    simp
  · have c : (1 ≤ i ∧ (i - 1) % 2 = l ∧ (i - 1) / 2 < u + 1) ↔ (1 ≤ i ∧ (i - 1) % 2 = l ∧ (i - 1) / 2 < u) := by
      omega
    rw [decide_eq_false e, show m64 false = 0 from rfl]
    simp only [c]
    simp

/-- Units one after the other. -/
theorem SelV.steps {m₀ : Mem} {B : Addr} {i : Nat} {ini : Nat → Nat → BitVec 64} (hi : i < 2 ^ 32) :
    ∀ (k : Nat) {u : Nat} {σ : Sel}, SelV m₀ B i ini u σ → 2 * (u + k) < 2 ^ 32 →
      SelV m₀ B i ini (u + k) (stepN m₀ (bc32 (BitVec.ofNat 32 i)) (bc32 (BitVec.ofNat 32 2)) k σ)
  | 0, _, _, h, _ => h
  | k + 1, u, σ, h, hk => by
    rw [stepN, show u + (k + 1) = (u + 1) + k by omega]
    exact SelV.steps hi k (h.step (by omega) hi) (by omega)

/-- After all 16 units from cleared accumulators: entry `i - 1` in the quadword of its parity. -/
theorem accW_16 {m₀ : Mem} {B : Addr} {i : Nat} (hi1 : 1 ≤ i) (hi : i ≤ 32) {q l : Nat} :
    accW m₀ B i (fun _ _ => 0) 16 q l =
      if (i - 1) % 2 = l then m₀.readW (B + BitVec.ofNat 64 (8 * (i - 1) + 256 * q)) 64 else 0 := by
  unfold accW
  simp only []
  by_cases e : (i - 1) % 2 = l
  · simp only [e, show 1 ≤ i ∧ True ∧ (i - 1) / 2 < 16 by omega, true_and, ↓reduceIte]
    simp
  · simp only [e, false_and, and_false, ↓reduceIte]
    simp

/-- Index zero keeps the accumulators. -/
theorem accW_0 (m₀ : Mem) (B : Addr) (ini : Nat → Nat → BitVec 64) (u q l : Nat) :
    accW m₀ B 0 ini u q l = ini q l := by
  unfold accW; simp

/-- The two quadwords of an accumulator or'd: the entry's word. -/
theorem fold_word {m₀ : Mem} {B : Addr} {i : Nat} (hi1 : 1 ≤ i) (hi : i ≤ 32) {q : Nat} :
    accW m₀ B i (fun _ _ => 0) 16 q 0 ||| accW m₀ B i (fun _ _ => 0) 16 q 1 =
      m₀.readW (B + BitVec.ofNat 64 (8 * (i - 1) + 256 * q)) 64 := by
  rw [accW_16 hi1 hi, accW_16 hi1 hi]
  rcases Nat.mod_two_eq_zero_or_one (i - 1) with e | e <;> simp [e]

/-! ## The start of a selection -/

theorem shuf0 (x : BitVec 128) : shufDwords x 0 = bc32 (dword x 0) := rfl

theorem ctr0_eq :
    shufDwords (XBinOp.eval .punpckldq ((0 : BitVec 64) ++ BitVec.ofNat 64 1) ((0 : BitVec 64) ++ BitVec.ofNat 64 2))
      0x50 = ctrv 0 := by decide

theorem inc_eq : shufDwords ((0 : BitVec 64) ++ BitVec.ofNat 64 2) 0 = bc32 (BitVec.ofNat 32 2) := by decide

/-- The fixed part of `selSet`: the column pointer, the counter, its step and the index. -/
theorem selSetHead_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : CTR + 16 ≤ size)
    {i : Nat} (h8 : s.gpr .r8 = BitVec.ofNat 64 i) (hi : i < 2 ^ 32) :
    WP isa (.block [.store (sc COLP) .rdx, .mov32 .rax (.imm 1), .xop (.movq .xmm12 .rax), .mov32 .rax (.imm 2),
        .xop (.movq .xmm13 .rax), .xop (.pshufd .xmm14 .xmm13 0), .xop (.bin .punpckldq .xmm12 .xmm13),
        .xop (.pshufd .xmm12 .xmm12 0x50), .movdquStore (sc CTR) .xmm12, .xop (.movq .xmm15 .r8),
        .xop (.pshufd .xmm15 .xmm15 0)]) s fun t =>
      word t.mem base COLP = s.gpr .rdx ∧ t.mem.readW (off base CTR) 128 = ctrv 0 ∧
      t.xmm .xmm14 = bc32 (BitVec.ofNat 32 2) ∧ t.xmm .xmm15 = bc32 (BitVec.ofNat 32 i) ∧
      Fr [.rax] base selW s t ∧
      (∀ x, x ≠ .xmm12 → x ≠ .xmm13 → x ≠ .xmm14 → x ≠ .xmm15 → t.xmm x = s.xmm x) := by
  have hn := hs.nowrap
  rw [selW_sz] at hsz
  have hctrw : InRegions s.wr (off base CTR) 16 :=
    ⟨_, hs.wr, hs.contains (d := CTR) (by unfold CTR; omega_using [hsz]) (by decide)⟩
  have hcw : InRegions s.wr (off base COLP) 8 :=
    ⟨_, hs.wr, hs.contains (d := COLP) (by unfold COLP; omega_using [hsz]) (by decide)⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, ea_sc, hs.rdi, State.store64, hcw, ↓reduceIte,
    readSrc32, Option.map_some, State.setReg32, RegUpd.gpr_setReg, RegUpd.wr_setReg, RegUpd.wr_setXmm,
    RegUpd.mem_setReg, RegUpd.mem_setXmm, RegUpd.gpr_setXmm, RegUpd.rd_setReg, RegUpd.rd_setXmm, XOp.exec,
    State.store128, hctrw, Option.some.injEq, exists_eq_left', xmm_setXmm', RegUpd.xmm_setReg, reduceCtorEq]
  try simp only [imm32_eq (show 1 < 2 ^ 31 by decide), imm32_eq (show 2 < 2 ^ 31 by decide)]
  have O₁ : Outside base COLP 8 s.mem (s.mem.writeW (off base COLP) (s.gpr .rdx)) :=
    writeW_outside _ _ _ (by unfold COLP; omega_using [hsz, hn])
  have O₂ : ∀ (m : Mem) (v : BitVec 128), Outside base CTR 16 m (m.writeW (off base CTR) v) := fun m v =>
    writeW128_outside m base (d := CTR) v (by unfold CTR; omega_using [hsz, hn])
  refine ⟨?_, ?_, ?_, ?_, ⟨fun r hr => ?_, fun x hx => ?_, rfl, rfl⟩, fun x h12 h13 h14 h15 => ?_⟩
  · show Mem.readW _ (off base COLP) 64 = _
    try dsimp only
    try simp only [RegUpd.mem_setReg, RegUpd.mem_setXmm]
    rw [outside_readW (O₂ _ _) (fun k hk => by
      unfold COLP CTR; rw [ofs_off base (by omega_using [hsz, hn, hk])]; omega_using [hk])]
    exact word_writeW_self ..
  · rw [Mem.readW_writeW_self _ _ 16 _ (by decide)]; decide
  · decide
  · rw [shuf0, h8, dword_movq hi]
  · simp only [List.mem_singleton] at hr
    try dsimp only
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setXmm, hr, ↓reduceIte]
  · unfold selW at hx
    try dsimp only
    try simp only [RegUpd.mem_setXmm]
    rw [O₂ _ _ x (by simp only [COLP, CTR] at hx ⊢; omega_using [hx]), O₁ x (by simp only [COLP, CTR] at hx ⊢; omega_using [hx])]
  · simp [h12, h13, h14, h15]

/-- What a block of vector instructions keeps: the general-purpose registers, the memory and the
regions. -/
def VK (s t : State) : Prop := Keeps [] s t

theorem VK.trans {s₁ s₂ s₃ : State} (h₁ : VK s₁ s₂) (h₂ : VK s₂ s₃) : VK s₁ s₃ := Keeps.trans h₁ h₂

theorem VK.refl (s : State) : VK s s := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

/-- An SSE instruction writing `d`. -/
theorem xop_ok (s : State) (op : XOp) {d : XReg} {v : BitVec 128}
    (h : XOp.exec op s = s.setXmm d v) :
    WP isa (.block [.xop op]) s fun t => t.xmm d = v ∧ (∀ x, x ≠ d → t.xmm x = s.xmm x) ∧ VK s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, h, Option.some.injEq, exists_eq_left']
  exact ⟨by simp [xmm_setXmm'], fun x hx => by simp [xmm_setXmm', hx], fun _ _ => rfl, rfl, rfl, rfl⟩

/-- The accumulators cleared. -/
theorem clr_ok : ∀ (k : Nat) (s : State), k ≤ 12 →
    WP isa (.block ((List.range k).map fun q => .xop (.bin .pxor (selX q) (selX q)))) s fun t =>
      (∀ q < k, t.xmm (selX q) = 0) ∧ (∀ x, (∀ q < k, x ≠ selX q) → t.xmm x = s.xmm x) ∧ VK s t
  | 0, s, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, VK.refl s⟩
  | k + 1, s, hk => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (clr_ok k s (by omega)) fun t ⟨a, b, c⟩ => ?_
    refine WP.mono (xop_ok t _ (d := selX k) (v := 0) (by simp [XOp.exec, XBinOp.eval])) fun u ⟨a', b', c'⟩ =>
      ⟨fun q hq => ?_, fun x hx => ?_, c.trans c'⟩
    · by_cases e : q = k
      · subst e; exact a'
      · rw [b' _ fun h => e (selX_inj q (by omega) k (by omega) h)]; exact a q (by omega)
    · rw [b' _ (hx k (by omega)), b x fun q hq => hx q (by omega)]

/-- Accumulator `q`'s quadwords or'd into its low one. -/
theorem foldQ_ok (s : State) {q : Nat} (hq : q < 12) :
    WP isa (.block (foldQ q)) s fun t =>
      qword (t.xmm (selX q)) 0 = qword (s.xmm (selX q)) 0 ||| qword (s.xmm (selX q)) 1 ∧
      (∀ x, x ≠ selX q → x ≠ .xmm12 → t.xmm x = s.xmm x) ∧ VK s t := by
  obtain ⟨n12, -, -, -⟩ := selX_ne q hq
  rw [foldQ, show ([.xop (.bin .movdqa .xmm12 (selX q)), .xop (.bin .punpckhqdq .xmm12 .xmm12),
    .xop (.bin .por (selX q) .xmm12)] : List Instr) = [.xop (.bin .movdqa .xmm12 (selX q))] ++
    ([.xop (.bin .punpckhqdq .xmm12 .xmm12)] ++ [.xop (.bin .por (selX q) .xmm12)]) from rfl,
    WP.block_append_iff]
  refine WP.mono (xop_ok s _ (d := .xmm12) (v := s.xmm (selX q)) rfl) fun t₁ ⟨a₁, b₁, c₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (xop_ok t₁ _ (d := .xmm12) (v := XBinOp.eval .punpckhqdq (t₁.xmm .xmm12) (t₁.xmm .xmm12)) rfl)
    fun t₂ ⟨a₂, b₂, c₂⟩ => ?_
  refine WP.mono (xop_ok t₂ _ (d := selX q) (v := XBinOp.eval .por (t₂.xmm (selX q)) (t₂.xmm .xmm12)) rfl)
    fun t₃ ⟨a₃, b₃, c₃⟩ => ⟨?_, fun x h1 h2 => ?_, (c₁.trans c₂).trans c₃⟩
  · rw [a₃, por_eval, qword_or, a₂, b₂ _ n12, b₁ _ n12, a₁, XBinOp.eval, qword_app _ _ (by decide)]
    simp
  · rw [b₃ x h1, b₂ x h2, b₁ x h2]

/-- All accumulators folded. -/
theorem foldAll_ok : ∀ (k : Nat) (s : State), k ≤ 12 →
    WP isa (.block ((List.range k).flatMap foldQ)) s fun t =>
      (∀ q < k, qword (t.xmm (selX q)) 0 = qword (s.xmm (selX q)) 0 ||| qword (s.xmm (selX q)) 1) ∧
      (∀ x, (∀ q < k, x ≠ selX q) → x ≠ .xmm12 → t.xmm x = s.xmm x) ∧ VK s t
  | 0, s, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, VK.refl s⟩
  | k + 1, s, hk => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (foldAll_ok k s (by omega)) fun t ⟨a, b, c⟩ => ?_
    rw [List.flatMap_singleton]
    obtain ⟨n12, -, -, -⟩ := selX_ne k (by omega)
    refine WP.mono (foldQ_ok t (q := k) (by omega)) fun u ⟨a', b', c'⟩ => ⟨fun q hq => ?_, fun x hx h12 => ?_, c.trans c'⟩
    · by_cases e : q = k
      · subst e; rw [a', b _ (fun q' hq' h => by
          have := selX_inj q' (by omega) q (by omega) h.symm; omega) n12]
      · rw [b' _ (fun h => e (selX_inj q (by omega) k (by omega) h)) (selX_ne q (by omega)).1]; exact a q (by omega)
    · rw [b' x (hx k (by omega)) h12, b x (fun q hq => hx q (by omega)) h12]

/-- What a store of vector registers keeps: the general-purpose registers and the regions. -/
def GK (s t : State) : Prop := (∀ r, t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr

theorem GK.trans {s₁ s₂ s₃ : State} (h₁ : GK s₁ s₂) (h₂ : GK s₂ s₃) : GK s₁ s₃ :=
  ⟨fun r => (h₂.1 r).trans (h₁.1 r), h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩

/-- Two folded accumulators stored at `d`. -/
theorem st2_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat} (hd : d + 16 ≤ size)
    (hd63 : d + 16 < 2 ^ 63) (q : Nat) :
    WP isa (.block [.xop (.bin .punpcklqdq (selX q) (selX (q + 1))), .movdquStore (sc d) (selX q)]) s fun t =>
      word t.mem base d = qword (s.xmm (selX q)) 0 ∧ word t.mem base (d + 8) = qword (s.xmm (selX (q + 1))) 0 ∧
      Outside base d 16 s.mem t.mem ∧
      (∀ x, x ≠ selX q → t.xmm x = s.xmm x) ∧ GK s t := by
  have hn := hs.nowrap
  have hw : InRegions s.wr (off base d) 16 := ⟨_, hs.wr, hs.contains (d := d) hd (by decide)⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, ea_sc, RegUpd.gpr_setXmm, hs.rdi,
    State.store128, RegUpd.wr_setXmm, hw, ↓reduceIte, Option.some.injEq, exists_eq_left', xmm_setXmm']
  refine ⟨?_, ?_, ?_, fun x hx => ?_, fun _ => rfl, rfl, rfl⟩
  · show Mem.readW _ (base + BitVec.ofNat 64 d) 64 = _
    rw [show base + BitVec.ofNat 64 d = base + BitVec.ofNat 64 d + BitVec.ofNat 64 0 by simp,
      readW_writeW_inside _ _ _ (k := 0) (n := 8) (by decide) (by decide)]
    simp only [XBinOp.eval]
    rw [show (8 * 0 : Nat) = 64 * 0 from rfl]
    exact (qword_app _ _ (by decide)).trans (by simp)
  · show Mem.readW _ (base + BitVec.ofNat 64 (d + 8)) 64 = _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc,
      readW_writeW_inside _ _ _ (k := 8) (n := 8) (by decide) (by decide)]
    simp only [XBinOp.eval]
    exact (qword_app (qword (s.xmm (selX (q + 1))) 0) (qword (s.xmm (selX q)) 0) (i := 1) (by decide)).trans (by simp)
  · exact writeW128_outside _ _ _ (by omega)
  · simp [hx]

/-- The folded accumulators stored at `d`, two at a time. -/
theorem stores_ok {base : Addr} {size : Nat} {d : Nat} (hd : d + 96 ≤ size) (hd63 : d + 96 < 2 ^ 63) :
    ∀ (k : Nat) (s : State), k ≤ 6 → Scr s base size →
    WP isa (.block ((List.range k).flatMap fun i =>
        [.xop (.bin .punpcklqdq (selX (2 * i)) (selX (2 * i + 1))), .movdquStore (sc (d + 16 * i)) (selX (2 * i))])) s
      fun t => (∀ q < 2 * k, word t.mem base (d + 8 * q) = qword (s.xmm (selX q)) 0) ∧
        Outside base d (16 * k) s.mem t.mem ∧
        (∀ x, (∀ q < 12, x ≠ selX q) → t.xmm x = s.xmm x) ∧ (∀ q, 2 * k ≤ q → q < 12 → t.xmm (selX q) = s.xmm (selX q)) ∧
        GK s t
  | 0, s, _, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ => rfl, rfl, rfl⟩
  | k + 1, s, hk, hs => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (stores_ok hd hd63 k s (by omega) hs) fun t ⟨a, b, c, e, f⟩ => ?_
    rw [List.flatMap_singleton]
    have ht : Scr t base size := ⟨(f.1 _).trans hs.rdi, f.2.2 ▸ hs.wr, hs.nowrap⟩
    refine WP.mono (st2_ok ht (d := d + 16 * k) (by omega) (by omega) (2 * k))
      fun u ⟨a', b', c', e', f'⟩ => ⟨fun q hq => ?_, ?_, fun x hx => ?_, fun q hq hq12 => ?_, f.trans f'⟩
    · by_cases h1 : q < 2 * k
      · rw [c'.word (by omega) (by omega)]; exact a q h1
      · by_cases h2 : q = 2 * k
        · subst h2; rw [show d + 8 * (2 * k) = d + 16 * k by omega, a', e _ (Nat.le_refl _) (by omega)]
        · rw [show q = 2 * k + 1 by omega, show d + 8 * (2 * k + 1) = d + 16 * k + 8 by omega, b',
            e _ (by omega) (by omega)]
    · exact (b.mono (Nat.le_refl _) (by omega)).trans (c'.mono (by omega) (by omega))
    · rw [e' _ (hx _ (by omega)), c x hx]
    · rw [e' _ (fun h => by have := selX_inj q hq12 (2 * k) (by omega) h; omega), e q (by omega) hq12]

/-! ## The table by columns -/

theorem getElem?_flatMap_unif {α β : Type} (f : α → List β) {K : Nat} : ∀ (l : List α),
    (∀ x ∈ l, (f x).length = K) → ∀ i r, r < K → (l.flatMap f)[i * K + r]? = l[i]?.bind fun x => (f x)[r]?
  | [], _, _, _, _ => by simp
  | x :: l, h, i, r, hr => by
    rw [List.flatMap_cons]
    have hx := h x (List.mem_cons_self ..)
    cases i with
    | zero => rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by omega)]; rfl
    | succ i =>
      rw [List.getElem?_append_right (by rw [hx, Nat.succ_mul]; omega), hx,
        show (i + 1) * K + r - K = i * K + r by rw [Nat.succ_mul]; omega,
        getElem?_flatMap_unif f l (fun y hy => h y (List.mem_cons_of_mem _ hy)) i r hr]
      rfl

/-- Word `q` of entry `e` of table `c`, by columns: word `q mod 6` of its `x` (`q < 6`) or `y`. -/
theorem cols_word {tbl : List (List (Nat × Nat))} (hl : ∀ t ∈ tbl, t.length = 32) {c q e : Nat} (hc : c < tbl.length)
    (hq : q < 12) (he : e < 32) :
    (Impl.Weierstrass.tcombWordsCols 6 tbl).getD (c * 384 + (q * 32 + e)) 0 =
      Impl.Weierstrass.wordOf (if q < 6 then (VG.Proof.Weierstrass.combAt tbl c e).1 else (VG.Proof.Weierstrass.combAt tbl c e).2) (q % 6) := by
  unfold Impl.Weierstrass.tcombWordsCols
  rw [List.getD_eq_getElem?_getD, getElem?_flatMap_unif _ (K := 384) tbl (fun t ht => by
    simp only [List.length_flatMap, List.length_map, hl t ht, List.map_const', List.length_range]; decide) c _
    (by omega)]
  have ht := hl _ (List.getElem_mem hc)
  rw [List.getElem?_eq_getElem hc]
  simp only [Option.bind_some]
  rw [getElem?_flatMap_unif _ (K := 32) (List.range (2 * 6)) (fun _ _ => by rw [List.length_map, ht]) q e he,
    List.getElem?_range (by omega)]
  simp only [Option.bind_some, List.getElem?_map, List.getElem?_eq_getElem (show e < tbl[c].length by omega),
    Option.map_some, Option.getD_some]
  unfold VG.Proof.Weierstrass.combAt
  have h1 : tbl.getD c [] = tbl[c] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show e < tbl[c].length by omega)]
  rfl

/-! ## The next selection's comb -/

/-- `rbx` kept at `RBXW`, and `rbx - 1` but `0` for `0` in `rbx` and `rax`. -/
theorem clamp_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : RBXW + 8 ≤ size) {v : Nat}
    (hb : s.gpr .rbx = BitVec.ofNat 64 v) (hv : v < 2 ^ 63) :
    WP isa (.block clamp) s fun t => word t.mem base RBXW = BitVec.ofNat 64 v ∧
      t.gpr .rbx = BitVec.ofNat 64 (v - 1) ∧ t.gpr .rax = BitVec.ofNat 64 (v - 1) ∧
      Fr [.rax, .rbx] base (fun y => RBXW ≤ y ∧ y < RBXW + 8) s t ∧ t.xmm = s.xmm ∧ t.syms = s.syms := by
  have hn := hs.nowrap
  have hw : InRegions s.wr (off base RBXW) 8 := ⟨_, hs.wr, hs.contains (d := RBXW) hsz (by decide)⟩
  apply WP.of_runBlock
  simp only [clamp, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some, ea_sc,
    hs.rdi, State.store64, hw, ↓reduceIte, RegUpd.gpr_setReg, RegUpd.cf_setReg,
    RegUpd.cf_arithFlags, RegUpd.mem_setReg, RegUpd.mem_arithFlags, Option.some.injEq,
    exists_eq_left', hb, Option.map_some]
  have hval : BitVec.ofNat 64 v - BitVec.signExtend 64 (1 : BitVec 32) + BitVec.signExtend 64 (0 : BitVec 32) +
      BitVec.setWidth 64 (BitVec.ofBool (decide ((BitVec.ofNat 64 v).toNat < (BitVec.signExtend 64 (1 : BitVec 32)).toNat))) =
      BitVec.ofNat 64 (v - 1) := by
    rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 by decide, show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide]
    by_cases h0 : v = 0
    · subst h0; decide
    · have hv' : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [hv', show decide (v < (1#64).toNat) = false by simp; omega]
      rw [show BitVec.setWidth 64 (BitVec.ofBool false) = 0#64 by decide, BitVec.add_zero, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hv', BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  rw [hval]
  have O₁ : Outside base RBXW 8 s.mem (s.mem.writeW (off base RBXW) (BitVec.ofNat 64 v)) :=
    writeW_outside _ _ _ (by unfold RBXW at hsz ⊢; omega)
  refine ⟨word_writeW_self .., rfl, by simp, ⟨fun r hr => ?_, fun x hx => ?_, rfl, rfl⟩, ?_, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RegUpd.gpr_setReg, hr.1, hr.2]
  · simp only [RegUpd.mem_setReg, RegUpd.mem_arithFlags]
    exact O₁ x (by omega)
  · simp [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]

/-- The selection's start state. -/
def sel0 (clr : Bool) (acc : Nat → BitVec 128) (B : Addr) : Sel :=
  ⟨fun q => if clr then 0 else acc q, ctrv 0, B⟩

/-- `selSet`: the selection at its start, the accumulators cleared if `clr`. -/
theorem selSet_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : CTR + 16 ≤ size)
    {i : Nat} (h8 : s.gpr .r8 = BitVec.ofNat 64 i) (hi : i < 2 ^ 32) (clr : Bool) :
    WP isa (.block (selSet clr)) s fun t =>
      SelAt base (bc32 (BitVec.ofNat 32 i)) (bc32 (BitVec.ofNat 32 2)) (sel0 clr (fun q => s.xmm (selX q)) (s.gpr .rdx)) t ∧
      Fr [.rax] base selW s t ∧ (∀ x, (∀ q < 12, x ≠ selX q) → x ≠ .xmm12 → x ≠ .xmm13 → x ≠ .xmm14 → x ≠ .xmm15 →
        t.xmm x = s.xmm x) ∧ t.syms = s.syms := by
  rw [selSet, WP.block_append_iff]
  refine WP.mono_syms (selSetHead_ok hs hsz h8 hi) fun t ⟨c₁, k₁, x14, x15, f₁, x₁⟩ sy₁ => ?_
  cases clr with
  | false =>
    refine WP.block_nil ⟨⟨fun q hq => ?_, k₁, c₁, x15, x14⟩, f₁, fun x _ h12 h13 h14 h15 => x₁ x h12 h13 h14 h15, sy₁⟩
    obtain ⟨n12, n13, n14, n15⟩ := selX_ne q hq
    simp [sel0, x₁ _ n12 n13 n14 n15]
  | true =>
    simp only [↓reduceIte]
    refine WP.mono_syms (clr_ok 12 t (Nat.le_refl _)) fun u ⟨a, b, c⟩ sy₂ => ⟨⟨fun q hq => ?_, ?_, ?_, ?_, ?_⟩,
      ?_, fun x hx h12 h13 h14 h15 => ?_, sy₂.trans sy₁⟩
    · simp [sel0, a q hq]
    · rw [c.2.1]; exact k₁
    · rw [c.2.1]; exact c₁
    · rw [b _ fun q hq => (selX_ne q hq).2.2.2.symm]; exact x15
    · rw [b _ fun q hq => (selX_ne q hq).2.2.1.symm]; exact x14
    · exact f₁.trans (Fr.of_keeps (rs := [.rax]) (W := selW) (base := base) (c.mono fun _ h => absurd h List.not_mem_nil))
    · rw [b x fun q hq h => hx q hq h, x₁ x h12 h13 h14 h15]

section
variable (K : TCombCfg) (tsym : String)

/-- `selBegin`: the selection of entry `i` of table `g mod 16`, from `rbx = g`. -/
theorem selBegin_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : CTR + 16 ≤ size)
    (htb : TCombCfg.tblBytes { K with tsym := tsym } = 3072) {g i : Nat} {T : Addr}
    (hb : s.gpr .rbx = BitVec.ofNat 64 g) (hg : g < 64) (h8 : s.gpr .r8 = BitVec.ofNat 64 i) (hi : i < 2 ^ 32)
    (hT : s.syms tsym = T) :
    WP isa (.block (selBegin K tsym)) s fun t =>
      SelAt base (bc32 (BitVec.ofNat 32 i)) (bc32 (BitVec.ofNat 32 2))
        (sel0 true (fun q => s.xmm (selX q)) (T + BitVec.ofNat 64 (g % 16 * 3072))) t ∧
      Fr [.rax, .rcx, .rdx] base selW s t ∧ (∀ x, (∀ q < 12, x ≠ selX q) → x ≠ .xmm12 → x ≠ .xmm13 → x ≠ .xmm14 →
        x ≠ .xmm15 → t.xmm x = s.xmm x) ∧ t.syms = s.syms := by
  rw [selBegin, WP.block_append_iff]
  refine WP.mono (selSetupG_ok { K with tsym := tsym } s hb (st := 4) (nc := 16) (by omega) (by decide) (by decide)
    (by omega) hT (by rw [htb]; decide)) fun t ⟨d₁, k₁, x₁, y₁⟩ => ?_
  have ht : Scr t base size := hs.of_keeps k₁ (by decide)
  rw [htb] at d₁
  refine WP.mono (selSet_ok ht hsz (by rw [k₁.1 _ (by decide)]; exact h8) hi true) fun u ⟨a, f, x, y⟩ => ?_
  rw [d₁] at a
  refine ⟨?_, (Fr.of_keeps k₁).trans (f.mono (fun r hr => by rw [List.mem_singleton.mp hr]; decide) fun _ h => h),
    fun z hz h12 h13 h14 h15 => (x z hz h12 h13 h14 h15).trans (by rw [x₁]), y.trans y₁⟩
  · simpa [sel0, x₁] using a

/-- `zeroSel`: units that keep the accumulators, from the table at `tsym`. -/
theorem zeroSel_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : CTR + 16 ≤ size) {T : Addr}
    (hT : s.syms tsym = T) :
    WP isa (.block (zeroSel tsym)) s fun t =>
      SelAt base (bc32 (BitVec.ofNat 32 0)) (bc32 (BitVec.ofNat 32 2)) (sel0 false (fun q => s.xmm (selX q)) T) t ∧
      Fr [.rax, .rdx, .r8] base selW s t ∧ (∀ x, (∀ q < 12, x ≠ selX q) → x ≠ .xmm12 → x ≠ .xmm13 → x ≠ .xmm14 →
        x ≠ .xmm15 → t.xmm x = s.xmm x) ∧ t.syms = s.syms := by
  rw [zeroSel, WP.block_append_iff]
  refine WP.mono (show WP isa (.block [.leaSym .rdx tsym, .alu32 .xor .r8 (.reg .r8)]) s fun t =>
      t.gpr .rdx = T ∧ t.gpr .r8 = BitVec.ofNat 64 0 ∧ Keeps [.rdx, .r8] s t ∧ t.xmm = s.xmm ∧ t.syms = s.syms by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32, readSrc32, hT, 
      Option.bind_some, RegUpd.gpr_setReg, State.setReg32, RegUpd.gpr_arithFlags, Option.some.injEq,
      exists_eq_left', RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    refine ⟨by simp, by simp, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, by simp, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RegUpd.gpr_setReg, hr.1, hr.2]) fun t ⟨d₁, e₁, k₁, x₁, y₁⟩ => ?_
  have ht : Scr t base size := hs.of_keeps k₁ (by decide)
  refine WP.mono (selSet_ok ht hsz e₁ (by decide) false) fun u ⟨a, f, x, y⟩ => ?_
  rw [d₁] at a
  refine ⟨?_, ((Fr.of_keeps k₁).mono (fun r hr => by revert r; decide) fun _ h => h).trans
    (f.mono (fun r hr => by rw [List.mem_singleton.mp hr]; decide) fun _ h => h),
    fun z hz h12 h13 h14 h15 => (x z hz h12 h13 h14 h15).trans (by rw [x₁]), y.trans y₁⟩
  · simpa [sel0, x₁] using a

end

/-- A unit's reads from the table at `T`, `o` bytes in, are of the table. -/
theorem unitRd_tbl {s : State} {base : Addr} {size : Nat} {T : Addr} {ws : List (BitVec 64)} (hTM : TblMem s T ws)
    (hout : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) {o : Nat}
    (ho : o + 2832 ≤ 8 * ws.length) {m₀ : Mem} (hm : ∀ x, size ≤ ofs base x → s.mem x = m₀ x) :
    UnitRd base size m₀ s (T + BitVec.ofNat 64 o) := by
  intro q hq
  obtain ⟨r, hr, hc⟩ := hTM.rd
  have hb : ∀ i < 16, size ≤ ofs base (T + BitVec.ofNat 64 o + BitVec.ofNat 64 (256 * q) + BitVec.ofNat 64 i) := by
    intro i hi
    have h := hout ((o + 256 * q + i) / 8) (by omega) ((o + 256 * q + i) % 8) (Nat.mod_lt _ (by decide))
    rw [bv_add_ofNat] at h
    rw [bv_add_ofNat, bv_add_ofNat]
    rwa [show 8 * ((o + 256 * q + i) / 8) + (o + 256 * q + i) % 8 = o + (256 * q + i) by omega] at h
  refine ⟨⟨r, hr, by rw [bv_add_ofNat]; exact Region.contains_off hc (by omega)⟩,
    Mem.readW_congr fun i hi => hm _ (hb i (by omega)), hb⟩

/-- The units of a selection from the table at `T`, `o` bytes in. -/
theorem selOk_tbl {s : State} {base : Addr} {size : Nat} {T : Addr} {ws : List (BitVec 64)} (hTM : TblMem s T ws)
    (hout : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) {o n : Nat}
    (ho : o + 16 * n + 2816 ≤ 8 * ws.length) {m₀ : Mem} (hm : ∀ x, size ≤ ofs base x → s.mem x = m₀ x)
    {idx inc : BitVec 128} {σ : Sel} (hσ : SelAt base idx inc σ s)
    (hc : σ.colp = T + BitVec.ofNat 64 o) : SelOk base size m₀ idx inc σ n s :=
  ⟨hσ, fun j hj => by rw [hc, bv_add_ofNat]; exact unitRd_tbl hTM hout (by omega) hm⟩

section
variable (K : TCombCfg) (tsym : String)

/-- `nextSel` from `rbx = v`: the selection of comb `v - 1` (`0` for `v = 0`), its entry from the planes of the
bits of `B`, then `rbx = v` again. -/
theorem nextSel_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : RBXW + 8 ≤ size)
    (htb : TCombCfg.tblBytes { K with tsym := tsym } = 3072) (hw6 : K.w = 6) (hbz : K.bits + 384 ≤ size)
    {v B : Nat} {T : Addr} (hb : s.gpr .rbx = BitVec.ofNat 64 v) (hv : v < 64)
    (hbits : ∀ q < 384, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hbW : RBXW + 8 ≤ K.bits ∨ K.bits + 384 ≤ RBXW) (hbS : CTR + 16 ≤ K.bits) (hT : s.syms tsym = T) :
    WP isa (.block (nextSel K tsym)) s fun t =>
      SelAt base (bc32 (BitVec.ofNat 32 (hIdx B K.w 1 (v - 1) 0 + 1))) (bc32 (BitVec.ofNat 32 2))
        (sel0 true (fun _ => 0) (T + BitVec.ofNat 64 ((v - 1) % 16 * 3072))) t ∧
      t.gpr .rbx = BitVec.ofNat 64 v ∧ word t.mem base RBXW = BitVec.ofNat 64 v ∧
      Fr [.rax, .rbx, .rcx, .rdx, .r8] base (fun y => selW y ∨ (RBXW ≤ y ∧ y < RBXW + 8)) s t ∧ t.syms = s.syms := by
  have hn := hs.nowrap
  simp only [nextSel, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (clamp_ok hs hsz hb (by omega)) fun t₁ ⟨w₁, b₁, _, f₁, x₁, y₁⟩ => ?_
  have hs₁ := f₁.scr hs (by decide)
  rw [WP.block_append_iff]
  have hbits₁ : ∀ q < K.w * 64, t₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 := fun q hq => by
    rw [hw6] at hq
    rw [f₁.mem _ (by rw [ofs_off0 base (by omega)]; unfold RBXW at hbW ⊢; omega)]; exact hbits q hq
  refine WP.mono_syms (hdigit_ok K hs₁ (B := B) (st := 1) (i := 0) (c := v - 1) (N := K.w * 64) (by omega) (by omega)
    (by omega) (by decide) (by rw [hw6]; omega) (by rw [hw6]; omega) b₁ hbits₁) fun t₂ ⟨_, r₂, k₂⟩ sy₂ => ?_
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  rw [WP.block_append_iff]
  have hidx := hIdx_lt B K.w 1 (v - 1) 0
  have h32 : 2 ^ (K.w - 1) = 32 := by rw [hw6]
  refine WP.mono (selBegin_ok K tsym (T := T) hs₂ (by unfold RBXW at hsz; unfold CTR; omega) htb (g := v - 1)
    (by rw [k₂.1 _ (by decide), b₁]) (by omega) r₂ (by omega)
    (by rw [sy₂, y₁, hT])) fun t₃ ⟨a₃, f₃, x₃, y₃⟩ => ?_
  have hs₃ := f₃.scr hs₂ (by decide)
  apply WP.of_runBlock
  have hm₃ : word t₃.mem base RBXW = BitVec.ofNat 64 v := by
    rw [f₃.word (fun i hi h => by unfold selW COLP CTR RBXW at h; omega) (by decide),
      show word t₂.mem base RBXW = word t₁.mem base RBXW by rw [k₂.2.1]]
    exact w₁
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc_sc hs₃ (d := RBXW) hsz, Option.map_some,
    RegUpd.gpr_setReg, ↓reduceIte, Option.some.injEq, exists_eq_left', hm₃]
  refine ⟨⟨fun q hq => ?_, a₃.ctr, a₃.colp, a₃.idx, a₃.inc⟩, trivial, by simpa [RegUpd.mem_setReg] using hm₃,
    ⟨fun r hr => ?_, fun x hx => ?_, f₃.rd.trans
    (k₂.2.2.1.trans f₁.rd), f₃.wr.trans (k₂.2.2.2.trans f₁.wr)⟩, ?_⟩
  · rw [RegUpd.xmm_setReg, a₃.acc q hq]
    simp [sel0]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, hr.2.1, ↓reduceIte]
    rw [f₃.gpr r (by simp [hr.1, hr.2.2.1, hr.2.2.2.1]), k₂.1 r (by simp [hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]),
      f₁.gpr r (by simp [hr.1, hr.2.1])]
  · simp only [RegUpd.mem_setReg]
    rw [f₃.mem x fun h => hx (.inl h), k₂.2.1, f₁.mem x fun h => hx (.inr h)]
  · show t₃.syms = s.syms
    rw [y₃, sy₂, y₁]

end

theorem sum_const {α : Type} : ∀ (l : List α) (k : Nat), (l.map fun _ => k).sum = l.length * k
  | [], _ => by simp
  | _ :: l, k => by rw [List.map_cons, List.sum_cons, sum_const l k, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- `fold`: the entry `i - 1` of table `c` of the tables by columns at `T` (in `m₀`), from the accumulators
after its 16 units, to `E.x` and `E.y`. -/
theorem fold_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hex : K.E.x + 96 ≤ size)
    (hex63 : K.E.x + 96 < 2 ^ 63) {m₀ : Mem} {T : Addr} {tbl : List (List (Nat × Nat))}
    (hTM : ∀ k < (Impl.Weierstrass.tcombWordsCols 6 tbl).length,
      m₀.readW (T + BitVec.ofNat 64 (8 * k)) 64 = (Impl.Weierstrass.tcombWordsCols 6 tbl).getD k 0)
    (hl : ∀ t ∈ tbl, t.length = 32) {c i : Nat} (hc : c < tbl.length) (hi1 : 1 ≤ i) (hi : i ≤ 32)
    (hacc : ∀ q < 12, ∀ l < 2, qword (s.xmm (selX q)) l = accW m₀ (T + BitVec.ofNat 64 (c * 3072)) i (fun _ _ => 0) 16 q l)
    (hx : (VG.Proof.Weierstrass.combAt tbl c (i - 1)).1 < 2 ^ (64 * 6))
    (hy : (VG.Proof.Weierstrass.combAt tbl c (i - 1)).2 < 2 ^ (64 * 6)) :
    WP isa (.block (fold K)) s fun t =>
      wordsVal t.mem base K.E.x 6 = (VG.Proof.Weierstrass.combAt tbl c (i - 1)).1 ∧
      wordsVal t.mem base (K.E.x + 48) 6 = (VG.Proof.Weierstrass.combAt tbl c (i - 1)).2 ∧
      Outside base K.E.x 96 s.mem t.mem ∧ GK s t := by
  rw [fold, WP.block_append_iff]
  refine WP.mono (foldAll_ok 12 s (Nat.le_refl _)) fun t₁ ⟨a₁, _, c₁⟩ => ?_
  have hs₁ : Scr t₁ base size := hs.of_keeps c₁ (by decide)
  refine WP.mono (stores_ok hex hex63 6 t₁ (Nat.le_refl _) hs₁) fun t ⟨a, b, _, _, g⟩ => ?_
  have hlen : (Impl.Weierstrass.tcombWordsCols 6 tbl).length = 384 * tbl.length := by
    unfold Impl.Weierstrass.tcombWordsCols
    rw [List.length_flatMap]
    rw [show (tbl.map fun t => ((List.range (2 * 6)).flatMap fun c => t.map fun e =>
        Impl.Weierstrass.wordOf (if c < 6 then e.1 else e.2) (c % 6)).length) = tbl.map fun _ => 384 from
      List.map_congr_left fun t ht => by
        simp only [List.length_flatMap, List.length_map, hl t ht, List.map_const', List.length_range]; decide]
    rw [sum_const tbl 384, Nat.mul_comm]
  have hw : ∀ q < 12, word t.mem base (K.E.x + 8 * q) =
      Impl.Weierstrass.wordOf (if q < 6 then (VG.Proof.Weierstrass.combAt tbl c (i - 1)).1
        else (VG.Proof.Weierstrass.combAt tbl c (i - 1)).2) (q % 6) := fun q hq => by
    rw [a q (by omega), a₁ q hq, hacc q hq 0 (by decide), hacc q hq 1 (by decide), fold_word hi1 hi, bv_add_ofNat,
      show c * 3072 + (8 * (i - 1) + 256 * q) = 8 * (c * 384 + (q * 32 + (i - 1))) by omega,
      hTM _ (by rw [hlen]; have := Nat.mul_le_mul_left 384 (show c + 1 ≤ tbl.length by omega); omega),
      cols_word hl hc hq (by omega)]
  refine ⟨wordsVal_wordOf hx fun j hj => ?_, wordsVal_wordOf hy fun j hj => ?_, ?_, ?_⟩
  · rw [hw j (by omega)]; simp [show j < 6 by omega, Nat.mod_eq_of_lt hj]
  · rw [show K.E.x + 48 + 8 * j = K.E.x + 8 * (6 + j) by omega, hw (6 + j) (by omega)]
    simp only [show (6 + j) % 6 = j by omega, show ¬ (6 + j < 6) by omega, ↓reduceIte]
  · rw [← c₁.2.1]; exact b
  · exact ⟨fun r => (g.1 r).trans (c₁.1 r (by simp)), g.2.1.trans c₁.2.2.1, g.2.2.trans c₁.2.2.2⟩

/-! ## The selection's loop -/

/-- `rcx = rcx - 1`, `ZF` for zero. -/
theorem decRcx_ok (s : State) {k : Nat} (hk : 1 ≤ k) (hk' : k < 2 ^ 63) (hc : s.gpr .rcx = BitVec.ofNat 64 k) :
    WP isa (.block [.alu .sub .rcx (.imm 1)]) s fun t =>
      t.gpr .rcx = BitVec.ofNat 64 (k - 1) ∧ t.zf = some (decide (k - 1 = 0)) ∧ Keeps [.rcx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    RegUpd.gpr_setReg, ite_true, Option.some.injEq, exists_eq_left', hc, RegUpd.zf_setReg, RegUpd.zf_arithFlags]
  have e1 : (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 := by decide
  have hv : BitVec.ofNat 64 k - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)]
    omega
  rw [e1, hv]
  refine ⟨rfl, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · congr 1
    by_cases h : k - 1 = 0
    · rw [h]; simp
    · simp only [h, decide_false]
      apply beq_false_of_ne
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact h this
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

theorem movRcx_ok (s : State) {v : Nat} (hv : v < 2 ^ 31) :
    WP isa (.block [.mov32 .rcx (.imm (BitVec.ofNat 32 v))]) s fun t =>
      t.gpr .rcx = BitVec.ofNat 64 v ∧ Keeps [.rcx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some, State.setReg32,
    RegUpd.gpr_setReg, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨imm32_eq hv, fun q hq => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hq
  simp only [RegUpd.gpr_setReg, hq, ite_false]

/-- `selLoop`: the 16 units of a selection. -/
theorem selLoop_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : CTR + 16 ≤ size)
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} (hσ : SelOk base size m₀ idx inc σ 16 s) :
    WP isa selLoop s fun t => SelOk base size m₀ idx inc (stepN m₀ idx inc 16 σ) 0 t ∧
      Fr [.rax, .rcx] base selW s t ∧ (∀ x, (∀ q : Nat, q < 12 → x ≠ selX q) → x ≠ .xmm12 → x ≠ .xmm13 →
        t.xmm x = s.xmm x) ∧ t.syms = s.syms := by
  unfold selLoop
  refine WP.seq (WP.mono_syms (WP.vecKeep (by decide) (movRcx_ok s (v := 16) (by decide)))
    fun t₀ ⟨⟨c₀, k₀⟩, x₀, _⟩ sy₀ => ?_)
  have hs₀ := hs.of_keeps k₀ (by decide)
  have F₀ : Fr [.rax, .rcx] base selW s t₀ := (Fr.of_keeps k₀).mono (fun r hr => by
    rw [List.mem_singleton.mp hr]; decide) fun _ h => h
  refine countLoop_ok (Inv := fun k t => t.gpr .rcx = BitVec.ofNat 64 k ∧
      SelOk base size m₀ idx inc (stepN m₀ idx inc (16 - k) σ) k t ∧ Fr [.rax, .rcx] base selW s t ∧
      (∀ x, (∀ q : Nat, q < 12 → x ≠ selX q) → x ≠ .xmm12 → x ≠ .xmm13 → t.xmm x = s.xmm x) ∧ t.syms = s.syms)
    (n := 16) (fun k t h1 h2 ⟨c, S, F, X, Y⟩ => ?_) (fun t ⟨_, S, F, X, Y⟩ => ⟨S, F, X, Y⟩) (by decide)
    ⟨c₀, ?_, F₀, fun x _ _ _ => by rw [x₀], sy₀⟩
  · have ht := F.scr hs (by decide)
    rw [show 16 - k = (16 - k) by rfl] at S
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [WP.block_append_iff]
    refine WP.mono_syms (selUnitOk_ok ht hsz S) fun u ⟨Su, Fu, Xu⟩ syu => ?_
    have hu := Fu.scr ht (by decide)
    refine WP.mono_syms (WP.vecKeep (by decide) (decRcx_ok u (k := n + 1) (by omega) (by omega)
      (by rw [Fu.gpr _ (by decide), c]))) fun v ⟨⟨cv, zv, kv⟩, xv, _⟩ syv => ⟨⟨cv, ?_, ?_, ?_, ?_⟩, zv⟩
    · have SV := SelOk.of_fr Su (Fr.of_keeps (W := fun _ => False) (base := base) kv) (fun _ h => h.elim)
        hs.nowrap hsz fun x _ => by rw [xv]
      rw [show 16 - (n + 1 - 1) = 16 - (n + 1) + 1 by omega, stepN_succ']
      simpa using SV
    · exact (F.trans (Fu.mono (fun r hr => by rw [List.mem_singleton.mp hr]; decide) fun _ h => h)).trans
        ((Fr.of_keeps (W := fun _ => False) (base := base) kv).mono (fun r hr => by
          rw [List.mem_singleton.mp hr]; decide) fun _ h => h.elim)
    · intro x hx h12 h13; rw [xv, Xu x hx h12 h13, X x hx h12 h13]
    · rw [syv, syu, Y]
  · exact SelOk.of_fr hσ (Fr.of_keeps (W := fun _ => False) (base := base) k₀) (fun _ h => h.elim) hs.nowrap hsz
      fun x _ => by rw [x₀]

end VG.Proof.P384.X86_64.Pairs
