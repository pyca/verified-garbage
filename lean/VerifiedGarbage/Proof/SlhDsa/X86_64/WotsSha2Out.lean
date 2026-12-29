module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Prep
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsCall
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: what follows the steps of a group, apart from the steps' and the preparation's proofs.

/-!
# SLH-DSA (SHA2) on x86-64: the results of a group of chains

After the steps of a group, `Vec.out` takes one chain of the four key pairs
at a time from the rows: the signature's value, and the chain ends to the
lanes `B`. A group takes `ChainInv` from its first chain to the one after its
last (`group_ok`), and the loop of the groups to the end (`chains_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (WOTS_PRF WOTS_HASH sha2_128s)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout Wots.capture Wots.toB Wots.pro Wots.setup)
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Spec.Sha256 (Word wordBytes)
open VG.Proof.SlhDsa.X86_64.Wots4

variable {V : Vec} {stk : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}
variable {hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed}

/-! ## A chain's values to the messages of the lanes `A` -/

/-- Lane `k`'s message in `A`. -/
abbrev mR (S : Addr) (k : Nat) : Region := ⟨at' S (Layout.laneA k + 48), 16⟩

theorem mR_laneR (S : Addr) (k : Nat) : Region.Sub (mR S k) (laneR sha2_128s S k) :=
  la_sub (p := sha2_128s) (S := S) (k := k) (o := 32) (l := 16) (by decide) (by decide)

theorem bytes_of_words {m : Mem} {a : Addr} {f : Nat → Word} {r : Nat}
    (h : ∀ w < 4, m.readW (a + BitVec.ofNat 64 (4 * w)) 32 = bswap32 (f (r + w))) : bytesAt m a 16 = vb f r := by
  have e : ∀ w < 4, ∀ d < 4, m (a + BitVec.ofNat 64 (4 * w + d)) = (f (r + w)).extractLsb' (8 * (3 - d)) 8 := fun w hw d hd => by
    rw [← bswap32_byte _ d hd, ← h w hw, ← Mem.readW_byte _ _ hd, Offset.add_add]
  have e' : ∀ w < 4, [m (a + BitVec.ofNat 64 (4 * w + 0)), m (a + BitVec.ofNat 64 (4 * w + 1)), m (a + BitVec.ofNat 64 (4 * w + 2)),
      m (a + BitVec.ofNat 64 (4 * w + 3))] = wordBytes (f (r + w)) := fun w hw => by
    rw [e w hw 0 (by decide), e w hw 1 (by decide), e w hw 2 (by decide), e w hw 3 (by decide)]; rfl
  show ([m (a + BitVec.ofNat 64 (4 * 0 + 0)), m (a + BitVec.ofNat 64 (4 * 0 + 1)), m (a + BitVec.ofNat 64 (4 * 0 + 2)),
      m (a + BitVec.ofNat 64 (4 * 0 + 3))] ++ ([m (a + BitVec.ofNat 64 (4 * 1 + 0)), m (a + BitVec.ofNat 64 (4 * 1 + 1)),
      m (a + BitVec.ofNat 64 (4 * 1 + 2)), m (a + BitVec.ofNat 64 (4 * 1 + 3))] ++ ([m (a + BitVec.ofNat 64 (4 * 2 + 0)),
      m (a + BitVec.ofNat 64 (4 * 2 + 1)), m (a + BitVec.ofNat 64 (4 * 2 + 2)), m (a + BitVec.ofNat 64 (4 * 2 + 3))] ++
      ([m (a + BitVec.ofNat 64 (4 * 3 + 0)), m (a + BitVec.ofNat 64 (4 * 3 + 1)), m (a + BitVec.ofNat 64 (4 * 3 + 2)),
      m (a + BitVec.ofNat 64 (4 * 3 + 3))] ++ [])))) = _
  rw [e' 0 (by decide), e' 1 (by decide), e' 2 (by decide), e' 3 (by decide)]; rfl

/-- `toA`, after the words `done`. -/
structure TA (hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed) (f : Nat → Nat → Word) (u₀ : State) (done : Nat → Nat → Prop)
    (u : State) : Prop where
  base : Base hE u
  gpr : ∀ g, g ≠ .rax → u.gpr g = u₀.gpr g
  words : ∀ k < 4, ∀ w < 4, done k w → u.mem.readW (at' S (Layout.laneA k + 48 + 4 * w)) 32 = bswap32 (f k w)
  frame : Frame ((List.range 4).map (mR S)) u₀.mem u.mem

theorem TA.imp {f : Nat → Nat → Word} {u₀ u : State} {d d' : Nat → Nat → Prop} (h : TA hE f u₀ d u)
    (i : ∀ k < 4, ∀ w < 4, d' k w → d k w) : TA hE f u₀ d' u :=
  ⟨h.base, h.gpr, fun k hk w hw hd => h.words k hk w hw (i k hk w hw hd), h.frame⟩

theorem toA_ok {f : Nat → Nat → Word} {r b : Nat} {u : State} (hb : Base hE u)
    (h8 : u.gpr .r8 = at' S b) (hin : ∀ k < 4, ∀ w < 4, b + V.at (r + w) k + 4 ≤ 1600)
    (hv : ∀ k < 4, ∀ w < 4, u.mem.readW (at' S (b + V.at (r + w) k)) 32 = f k w) :
    WP isa (.block (V.toA r)) u (TA hE f u fun _ _ => True) := by
  unfold Vec.toA
  refine WP.mono (wp_range_flatMap (P := fun K => TA hE f u fun k _ => k < K) 4
    ⟨hb, fun _ _ => rfl, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩ fun k hk v h => ?_)
    fun v h => h.imp fun k hk _ _ _ => hk
  refine WP.mono (wp_range_flatMap (P := fun W => TA hE f u fun k' w => k' < k ∨ (k' = k ∧ w < W)) 4
    (h.imp fun k' _ w _ c => by omega_using [c]) fun w hw v h => ?_) fun v h => h.imp fun k' _ w hw c => by omega_using [c, hw]
  have hi := hin k hk w hw
  have ea : v.ea (at_ .r8 (V.at (r + w) k)) = at' S (b + V.at (r + w) k) := by
    rw [at_off, h.gpr _ (by decide), h8, Offset.add_add]
  have hA : Layout.laneA k + 48 + 4 * w + 4 ≤ 65536 := by rw [laneA_eq]; omega_using [hk, hw]
  refine wp_mov32m ea (hE.inScr' h.base.rd h.base.wr (by omega_using [hi])) fun v₁ w₁ => wp_bswap32 fun v₂ w₂ => ?_
  have g₂ : ∀ g, g ≠ .rax → v₂.gpr g = v.gpr g := fun g hg => by rw [w₂.other g hg, w₁.other g hg]
  have b₂ := (h.base.regs w₁.mem w₁.rd w₁.wr fun g hg => w₁.other g (base_regs_ne hg)).regs w₂.mem w₂.rd w₂.wr
    fun g hg => w₂.other g (base_regs_ne hg)
  refine wp_store32 (a := at' S (Layout.laneA k + 48 + 4 * w)) (by rw [at_off, b₂.rbx]) (hE.inScr b₂.wr hA) fun v₃ w₃ =>
    WP.block_nil ?_
  have hm₂ : v₂.mem = v.mem := by rw [w₂.mem, w₁.mem]
  -- The value read, which the writes before have left.
  have val : (v₂.gpr .rax).setWidth 32 = bswap32 (f k w) := by
    rw [w₂.gpr, w₁.gpr, trunc_id, trunc_id, ← hv k hk w hw]
    refine congrArg _ (h.frame.readW (r := ⟨at' S (b + V.at (r + w) k), 4⟩) (by simp [Region.Contains]) (fun q hq => ?_) (by decide))
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp hk'
    exact Entry.dscr (Or.inl (by rw [laneA_eq]; omega_using [hi])) (by omega_using [hi]) (by rw [laneA_eq]; omega_using [this])
  have hsub : Region.Sub ⟨at' S (Layout.laneA k + 48 + 4 * w), 4⟩ (mR S k) := by
    show Region.Sub _ ⟨at' S (Layout.laneA k + 48), 16⟩
    rw [show at' S (Layout.laneA k + 48 + 4 * w) = at' S (Layout.laneA k + 48) + BitVec.ofNat 64 (4 * w) from (Offset.add_add ..).symm]
    exact Offset.sub_base _ (by omega_using [hw])
  have fr : Frame [⟨at' S (Layout.laneA k + 48 + 4 * w), 4⟩] v.mem v₃.mem := by
    rw [w₃.mem, hm₂]; exact frame_store (n := 4) _ rfl
  refine ⟨b₂.ofFrame w₃.rd w₃.wr (fun g _ => by rw [w₃.gpr]) (by rw [hm₂]; exact fr) (fun q hq => ?_) (fun q hq => ?_),
    fun g hg => by rw [w₃.gpr, g₂ g hg, h.gpr g hg], fun k' hk' w' hw' c => ?_, h.frame.trans (fr.sub fun q hq => ?_)⟩
  · rw [List.mem_singleton.mp hq]
    obtain ⟨R, hR, hs⟩ := laneR_tail (p := sha2_128s) sz hk S sig kp (σ.gpr .rsp) stk
    exact ⟨R, hR, fun x hx => hs x (mR_laneR S k x (hsub x hx))⟩
  · rw [List.mem_singleton.mp hq]
    exact (laneR_save (p := sha2_128s) sz hk S).sub_right fun x hx => mR_laneR S k x (hsub x hx)
  · rw [w₃.mem, hm₂]
    by_cases e : k' = k ∧ w' = w
    · rw [e.1, e.2, val]; exact Mem.readW_writeW_self32 _ _ _
    · rw [Mem.readW_writeW_sep (Offset.sep S (by rw [laneA_eq, laneA_eq]; omega_using [e, hw, hw', hk, hk'])
        (by rw [laneA_eq]; omega_using [hk', hw']) (by rw [laneA_eq]; omega_using [hk, hw])) (by decide)]
      exact h.words k' hk' w' hw' (by omega_using [c, e])
  · rw [List.mem_singleton.mp hq]
    exact ⟨mR S k, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, hsub⟩

theorem TA.la {f : Nat → Nat → Word} {u₀ u : State} (h : TA hE f u₀ (fun _ _ => True) u) {k r : Nat} {g : Nat → Word} (hk : k < 4)
    (e : ∀ w < 4, f k w = g (r + w)) : la sha2_128s u.mem S k 32 16 = vb g r :=
  bytes_of_words fun w hw => by
    rw [← e w hw, ← h.words k hk w hw trivial, Offset.add_add]; rfl

/-! ## One chain -/

/-- What `out` of chain `c` changes. -/
def OR (S sig : Addr) (c : Nat) : List Region :=
  (List.range 4).map (mR S) ++ [⟨sig + BitVec.ofNat 64 (c * 16), 16⟩] ++ (List.range 4).map fun k => bR sha2_128s S k c

theorem mR_far {S : Addr} {a l k : Nat} (hk : k < 4) (h : a + l ≤ 3344 ∨ 3808 ≤ a ∨ (∃ k' < 4, a + l ≤ 3296 + 128 * k' + 48 ∧ 3296 + 128 * k' ≤ a))
    (ha : a + l ≤ 65536) : Region.Disjoint ⟨at' S a, l⟩ (mR S k) :=
  Entry.dscr (by rw [laneA_eq]; rcases h with h | h | ⟨k', _, h, h'⟩ <;> omega) ha (by rw [laneA_eq]; omega_using [hk])

/-- A region apart from what `out` changes. -/
theorem OR_disj {R : Region} {c : Nat} (h₁ : ∀ k < 4, Region.Disjoint R (mR S k))
    (h₂ : Region.Disjoint R ⟨sig + BitVec.ofNat 64 (c * 16), 16⟩) (h₃ : ∀ k < 4, Region.Disjoint R (bR sha2_128s S k c)) :
    ∀ r ∈ OR S sig c, Region.Disjoint R r := by
  intro r hr
  simp only [OR, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
  rcases hr with (⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩
  · exact h₁ k hk
  · exact h₂
  · exact h₃ k hk

/-- The rows' words that the chains after `g` of a group need, from the memory `m₁` after the steps. -/
structure OInv (V : Vec) (hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed) (δ i e : Nat) (m₁ : Mem) (g : Nat) (u : State) :
    Prop where
  inv : ChainInv hE (i + g) u
  r8 : u.gpr .r8 = at' S (δ + 16 * g)
  r10 : u.gpr .r10 = BitVec.ofNat 64 e
  rows : ∀ o, o + 4 ≤ 1600 → u.mem.readW (at' S o) 32 = m₁.readW (at' S o) 32

/-- What the steps leave in the rows. -/
structure Rows (V : Vec) (σ : State) (S : Addr) (kp : Nat) (pkSeed a16 skSeed : List Byte) (δ i : Nat) (m : Mem) : Prop where
  hδ : δ < 64
  vals : ∀ j < 4 * V.G, vb (col V (at' S δ) m j) 0 = cv sha2_128s skSeed pkSeed a16 kp (j % 4) (i + j / 4) 15
  caps : ∀ j < 4 * V.G, i + j / 4 < 35 → vb (col V (at' S δ) m j) 16 =
    cv sha2_128s skSeed pkSeed a16 kp (j % 4) (i + j / 4) (digitAt σ.mem S (i + j / 4))

theorem frame3 {rs₁ rs₂ rs₃ : List Region} {m₀ m₁ m₂ m₃ : Mem} (h₁ : Frame rs₁ m₀ m₁) (h₂ : Frame rs₂ m₁ m₂) (h₃ : Frame rs₃ m₂ m₃) :
    Frame (rs₁ ++ rs₂ ++ rs₃) m₀ m₃ := frame_cat (frame_cat h₁ h₂) h₃

theorem out_ok (H : Ok V) {δ i e g : Nat} {m₁ : Mem} (R : Rows V σ S kp pkSeed a16 skSeed δ i m₁) (hg : g < V.G)
    (he : i + g < e) (he35 : e ≤ 35) {t : State} (h : OInv V hE δ i e m₁ g t) :
    WP isa (.block V.out) t fun u => (ctl u.mxcsr = ctl t.mxcsr → OInv V hE δ i e m₁ (g + 1) u) ∧
      u.zf = some (decide (i + g + 1 = e)) := by
  have hb := rowsLen H
  have hrl := rows_le H
  have hδ := R.hδ
  have hc : i + g < 35 := by omega_using [he, he35]
  have hc' : i + g < sha2_128s.len := hc
  have hd16 : digitAt σ.mem S (i + g) < 16 := hE.dig _ hc
  have hj : ∀ k < 4, 4 * g + k < 4 * V.G := fun k hk => by omega_using [hk, hg]
  have hj4 : ∀ k < 4, (4 * g + k) % 4 = k ∧ (4 * g + k) / 4 = g := fun k hk => by omega_using [hk]
  have hat : ∀ r k, k < 4 → δ + 16 * g + V.at r k = δ + V.at r (4 * g + k) := fun r k hk => by
    unfold Vec.at; omega_using []
  have hfit : ∀ r < 24, ∀ k < 4, δ + 16 * g + V.at r k + 4 ≤ 1600 := fun r hr k hk => by
    rw [hat r k hk]; have := at_lt H hr (hj k hk); omega_using [this, hrl, hδ]
  have hw : ∀ r < 24, ∀ k < 4, m₁.readW (at' S (δ + 16 * g + V.at r k)) 32 = col V (at' S δ) m₁ (4 * g + k) r := fun r hr k hk => by
    rw [hat r k hk]; unfold col rowW; rw [Offset.add_add]
  -- The pieces of memory that the code changes, apart.
  have mlow : ∀ o, o + 4 ≤ 1600 → ∀ r ∈ (List.range 4).map (mR S), Region.Disjoint ⟨at' S o, 4⟩ r := fun o ho r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact mR_far (List.mem_range.mp hk) (Or.inl (by omega_using [ho])) (by omega_using [ho])
  unfold Vec.out
  simp only [List.append_assoc]
  refine wp_movzx8 (a := at' S (Layout.oDigits + (i + g))) (ea_digit t h.inv.base.rbx h.inv.r13) (hE.inScr' h.inv.base.rd h.inv.base.wr
    (by rw [oDigits_eq]; omega_using [hc])) fun t₁ w₁ => ?_
  have b₁ : Base hE t₁ := h.inv.base.regs w₁.mem w₁.rd w₁.wr fun g hg => w₁.other g (by rintro rfl; revert hg; decide)
  have v14 : t₁.gpr .r14 = BitVec.ofNat 64 (digitAt σ.mem S (i + g)) := by
    rw [w₁.gpr, h.inv.base.digit sz hc']; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, digitAt, BitVec.toNat_ofNat]
  rw [show ∀ l : List Instr, [].append l = l from fun _ => rfl]
  refine WP.block_append (WP.mono (toA_ok (r := 16) (b := δ + 16 * g) (f := fun k w => col V (at' S δ) m₁ (4 * g + k) (16 + w)) b₁
    (by rw [w₁.other _ (by decide)]; exact h.r8) (fun k hk w hw => hfit _ (by omega_using [hw]) k hk)
    fun k hk w hw' => by rw [w₁.mem, h.rows _ (hfit _ (by omega_using [hw']) k hk)]; exact hw _ (by omega_using [hw']) k hk) fun t₂ T₂ => ?_)
  have la₂ : ∀ k < 4, la sha2_128s t₂.mem S k 32 16 = cv sha2_128s skSeed pkSeed a16 kp k (i + g) (digitAt σ.mem S (i + g)) := fun k hk => by
    have := R.caps _ (hj k hk) (by rw [(hj4 k hk).2]; exact hc)
    rw [(hj4 k hk).1, (hj4 k hk).2] at this
    exact (T₂.la hk fun _ _ => rfl).trans this
  refine WP.block_append (WP.mono (capture_ok hE sz hc' hd16 T₂.base (by rw [T₂.gpr _ (by decide), w₁.other _ (by decide)]; exact h.inv.r13)
    (by rw [T₂.gpr _ (by decide), v14]) la₂) fun t₃ ⟨b₃, g₃, s₃, f₃⟩ => ?_)
  have g₃' : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .rdi → r ≠ .r14 → t₃.gpr r = t.gpr r := fun r h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [g₃ r h₁ h₂ h₃ h₄ h₅, T₂.gpr r h₁, w₁.other r h₆]
  have rows₃ : ∀ o, o + 4 ≤ 1600 → t₃.mem.readW (at' S o) 32 = m₁.readW (at' S o) 32 := fun o ho => by
    rw [f₃.readW (r := ⟨at' S o, 4⟩) (by simp [Region.Contains]) (fun q hq => by
        rw [List.mem_singleton.mp hq]; exact scr_sig hE hc' (by rw [oSigTmp_eq]; omega_using [ho])) (by decide),
      T₂.frame.readW (r := ⟨at' S o, 4⟩) (by simp [Region.Contains]) (mlow o ho) (by decide), w₁.mem, h.rows o ho]
  refine WP.block_append (WP.mono (toA_ok (r := 0) (b := δ + 16 * g) (f := fun k w => col V (at' S δ) m₁ (4 * g + k) (0 + w)) b₃
    (by rw [g₃' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.r8)
    (fun k hk w hw => hfit _ (by omega_using [hw]) k hk)
    fun k hk w hw' => by rw [rows₃ _ (hfit _ (by omega_using [hw']) k hk)]; exact hw _ (by omega_using [hw']) k hk) fun t₄ T₄ => ?_)
  have la₄ : ∀ k < 4, la sha2_128s t₄.mem S k 32 16 = cv sha2_128s skSeed pkSeed a16 kp k (i + g) 15 := fun k hk => by
    have := R.vals _ (hj k hk)
    rw [(hj4 k hk).1, (hj4 k hk).2] at this
    exact (T₄.la hk fun _ _ => rfl).trans this
  have r13₄ : t₄.gpr .r13 = BitVec.ofNat 64 (i + g) := by
    rw [T₄.gpr _ (by decide), g₃' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.inv.r13
  refine toB_ok hE sz hc' T₄.base r13₄ fun t₅ b₅ g₅ e₅ f₅ => ?_
  refine wp_addi fun t₆ w₆ => wp_addi fun t₇ w₇ => wp_cmp fun t₈ g₈ m₈ rd₈ wr₈ _ _ zf₈ => WP.block_nil ?_
  have hm : t₈.mem = t₅.mem := by rw [m₈, w₇.mem, w₆.mem]
  have r13₇ : t₇.gpr .r13 = BitVec.ofNat 64 (i + (g + 1)) := by
    rw [w₇.gpr, w₆.other _ (by decide), g₅ _ (by decide) (by decide), r13₄,
      show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 from by decide, ← BitVec.ofNat_add]; rfl
  have g₇ : ∀ r, r ≠ .r8 → r ≠ .r13 → r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .rdi → r ≠ .r14 → t₇.gpr r = t.gpr r :=
    fun r a b h₁ h₂ h₃ h₄ h₅ h₆ => by
      rw [w₇.other r b, w₆.other r a, g₅ r h₁ h₃, T₄.gpr r h₁, g₃' r h₁ h₂ h₃ h₄ h₅ h₆]
  have r10₇ : t₇.gpr .r10 = BitVec.ofNat 64 e := by
    rw [g₇ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.r10
  -- All that changed.
  have fA : Frame ((List.range 4).map (mR S)) t.mem t₂.mem := by rw [← w₁.mem]; exact T₂.frame
  have F : Frame (OR S sig (i + g)) t.mem t₅.mem := by
    refine (frame3 (frame3 fA f₃ T₄.frame) (Frame.refl [] _) f₅).mono fun r hr => ?_
    simp only [OR, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with ((h | h) | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have mfar : ∀ {R : Region}, (∀ k < 4, Region.Disjoint R (mR S k)) → ∀ r ∈ (List.range 4).map (mR S), Region.Disjoint R r :=
    fun hR r hr => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr; exact hR k (List.mem_range.mp hk)
  have bfar : ∀ {R : Region}, (∀ k < 4, Region.Disjoint R (bR sha2_128s S k (i + g))) →
      ∀ r ∈ (List.range 4).map (fun k => bR sha2_128s S k (i + g)), Region.Disjoint R r :=
    fun hR r hr => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr; exact hR k (List.mem_range.mp hk)
  have smR : ∀ c < 35, ∀ k < 4, Region.Disjoint ⟨sig + BitVec.ofNat 64 (c * 16), 16⟩ (mR S k) := fun c hc k hk =>
    (scr_sig hE (i := c) (a := Layout.laneA k + 48) (l := 16) hc (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk])).symm
  refine ⟨fun hmx => ⟨⟨b₅.regs hm (by rw [rd₈, w₇.rd, w₆.rd]) (by rw [wr₈, w₇.wr, w₆.wr]) fun r hr => ?_, ?_, ?_, fun k hk => ?_,
    fun k hk i' hi' => ?_, fun i' hi' => ?_⟩, ?_, ?_, fun o ho => ?_⟩, ?_⟩
  · rw [g₈, w₇.other r (by rintro rfl; revert hr; decide), w₆.other r (by rintro rfl; revert hr; decide)]
  · exact hmx.trans h.inv.mx
  · rw [g₈, r13₇]
  · -- The lanes' fields.
    rw [hm]
    have hA : Layout.laneA k + sha2_128s.n + 20 = 3296 + 128 * k + 36 := rfl
    have hB : ∀ o, Layout.laneB k + sha2_128s.n + o = 3808 + 2208 * k + 16 + o := fun _ => rfl
    refine (h.inv.lanes k hk).frame F ?_ fun o ho₁ ho => ?_
    · refine OR_disj (fun k' hk' => ?_) (scr_sig hE hc' (by rw [hA, oSigTmp_eq]; omega_using [hk]))
        fun k' hk' => (bR_la sz hk' hc' hk (o := 20) (l := 4) (by decide) S).symm
      rw [hA]
      exact mR_far hk' (Or.inr (Or.inr ⟨k, hk, by omega_using [], by omega_using []⟩)) (by omega_using [hk])
    · refine OR_disj (fun k' hk' => ?_) (scr_sig hE hc' (by rw [hB, oSigTmp_eq]; omega_using [hk, ho]))
        fun k' hk' => (bR_fB sz hk' hc' hk ho₁ (by omega_using [ho]) S).symm
      rw [hB]
      exact mR_far hk' (Or.inr (Or.inl (by omega_using []))) (by omega_using [hk, ho])
  · -- The ends of the chains.
    have hi'l : i' < sha2_128s.len := by omega_using [hi', hc']
    rw [hm]
    by_cases c : i' = i + g
    · subst c; exact (e₅ k hk).trans (la₄ k hk)
    · refine Eq.trans ?_ (h.inv.ends k hk i' (by omega_using [hi', c]))
      have hf := bm_fit sz hk hi'l
      rw [laneB_eq, strideB_eq] at hf
      refine bytesAt_frame F (OR_disj (fun k' hk' => mR_far hk' (Or.inr (Or.inl ?_)) ?_) (bR_sig hE sz hk hi'l hc')
        fun k' hk' => bR_disj sz hk hi'l hk' hc' (Or.inr c) S) (by decide)
      · rw [laneB_eq]; omega_using []
      · rw [laneB_eq]; omega_using [hf, hk]
  · -- The signature's chains.
    rw [hm]
    by_cases c : i' = i + g
    · subst c
      have k₁ : sigC sha2_128s t₅.mem sig (i + g) = sigC sha2_128s t₃.mem sig (i + g) :=
        (bytesAt_frame f₅ (bfar fun k' hk' => (bR_sig hE sz hk' hc' hc').symm) (by decide)).trans
          (bytesAt_frame T₄.frame (mfar (smR _ hc)) (by decide))
      have k₂ : sigC sha2_128s t₂.mem sig (i + g) = sigC sha2_128s t.mem sig (i + g) := bytesAt_frame fA (mfar (smR _ hc)) (by decide)
      rw [k₁, s₃, k₂, h.inv.sigs _ hc']
      by_cases hP : InR kp idx
      · rw [ite_eq_left ⟨hP, rfl⟩, ite_eq_left ⟨hP, by omega_using []⟩]
      · rw [ite_eq_right (fun x => hP x.1), ite_eq_right (fun x => hP x.1), ite_eq_right (fun x => hP x.1)]
    · have k₁ : sigC sha2_128s t₅.mem sig i' = sigC sha2_128s t.mem sig i' :=
        bytesAt_frame F (OR_disj (smR _ hi') (sig_AZ hE sz hc' hi' c _ (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _))))))
          fun k' hk' => (bR_sig hE sz hk' hc' hi').symm) (by decide)
      rw [k₁, h.inv.sigs i' hi']
      by_cases hP : InR kp idx ∧ i' < i + g
      · rw [ite_eq_left hP, ite_eq_left ⟨hP.1, by omega_using [hP.2]⟩]
      · rw [ite_eq_right hP, ite_eq_right (fun x => hP ⟨x.1, by omega_using [x.2, c]⟩)]
  · rw [g₈, w₇.other _ (by decide), w₆.gpr, g₅ _ (by decide) (by decide), T₄.gpr _ (by decide),
      g₃' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.r8,
      show BitVec.signExtend 64 (16 : BitVec 32) = BitVec.ofNat 64 16 from by decide, Offset.add_add]; rfl
  · rw [g₈, r10₇]
  · rw [hm, ← h.rows o ho]
    refine F.readW (r := ⟨at' S o, 4⟩) (by simp [Region.Contains]) (OR_disj (fun k hk => mR_far hk (Or.inl (by omega_using [ho])) (by omega_using [ho]))
      (scr_sig hE hc' (by rw [oSigTmp_eq]; omega_using [ho])) fun k hk => ?_) (by decide)
    have hf := bm_fit sz hk hc'
    rw [laneB_eq, strideB_eq] at hf
    exact Entry.dscr (Or.inl (by rw [laneB_eq]; omega_using [ho])) (by omega_using [ho]) (by rw [laneB_eq]; omega_using [hf, hk])
  · rw [zf₈, r13₇, r10₇, zf_eq (by omega_using [hc]) (by omega_using [he35])]; rfl

/-! ## A group -/

/-- `ChainInv` through a change of `thash4`'s working space. -/
theorem inv_scr {i : Nat} {t u : State} (h : ChainInv hE i t) (hb : Base hE u) (hmx : ctl u.mxcsr = ctl t.mxcsr)
    (h13 : u.gpr .r13 = BitVec.ofNat 64 i) (F : Frame [⟨S, 1600⟩] t.mem u.mem) (hi : i ≤ 35) : ChainInv hE i u := by
  have far : ∀ {a l : Nat}, 1600 ≤ a → a + l ≤ 65536 → ∀ r ∈ [(⟨S, 1600⟩ : Region)], Region.Disjoint ⟨at' S a, l⟩ r :=
    fun h₁ h₂ r hr => by rw [List.mem_singleton.mp hr]; exact Offset.disjoint_base S h₁ (Nat.le_trans h₂ (by decide))
  refine ⟨hb, hmx.trans h.mx, h13, fun k hk => (h.lanes k hk).frame F (far ?_ ?_) fun o _ ho => far ?_ ?_, fun k hk i' hi' => ?_,
    fun i' hi' => ?_⟩
  · rw [laneA_eq]; omega_using []
  · show 3296 + 128 * k + 16 + 20 + 4 ≤ _; omega_using [hk]
  · rw [laneB_eq]; omega_using []
  · show 3808 + 2208 * k + 16 + o + 4 ≤ _; omega_using [hk, ho]
  · have hf := bm_fit sz hk (show i' < sha2_128s.len from Nat.lt_of_lt_of_le hi' hi)
    rw [laneB_eq, strideB_eq] at hf
    exact (bytesAt_frame F (far (by rw [laneB_eq]; omega_using []) (by rw [laneB_eq]; omega_using [hf, hk])) (by decide)).trans (h.ends k hk i' hi')
  · refine Eq.trans (bytesAt_frame F (fun r hr => ?_) (by decide)) (h.sigs i' hi')
    rw [List.mem_singleton.mp hr]
    have := scr_sig hE (i := i') (a := 0) (l := 1600) hi' (by decide)
    rw [show at' S 0 = S from BitVec.add_zero _] at this
    exact this.symm

theorem wp_cmova {d r : Reg} {is : List Instr} {s : State} {Q : State → Prop} {c z : Bool} (hc : s.cf = some c) (hz : s.zf = some z)
    (k : ∀ s', Upd s s' d (if !c && !z then s.gpr r else s.gpr d) → WP isa (.block is) s' Q) :
    WP isa (.block (.cmov .a d (.reg r) :: is)) s Q := by
  refine WP.cons (s' := if !c && !z then s.setReg d (s.gpr r) else s) ?_ (k _ ?_)
  · simp [exec, execCmov, readSrc, eval, hc, hz]
  · cases (!c && !z)
    · exact ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
    · exact Upd.setReg _ _ _

theorem bound_ok (H : Ok V) {i : Nat} (hi : i < 35) {u : State} (h13 : u.gpr .r13 = BitVec.ofNat 64 i) :
    WP isa (.block V.bound) u fun u' => u'.gpr .r10 = BitVec.ofNat 64 (min (i + V.G) 35) ∧ (∀ g, g ≠ .rax → g ≠ .r10 → u'.gpr g = u.gpr g) ∧
      u'.mem = u.mem ∧ u'.rd = u.rd ∧ u'.wr = u.wr := by
  have hG : V.G ≤ 4 := by have := rowsLen H; omega_using [this]
  unfold Vec.bound
  refine wp_mov fun u₁ w₁ => wp_addi fun u₂ w₂ => wp_mov32i fun u₃ w₃ => wp_cmp fun u₄ g₄ m₄ rd₄ wr₄ _ cf₄ zf₄ =>
    wp_cmova cf₄ zf₄ fun u₅ w₅ => WP.block_nil ⟨?_, fun g h₁ h₂ => ?_, ?_, ?_, ?_⟩
  · have e₁ : u₃.gpr .r10 = BitVec.ofNat 64 (i + V.G) := by
      rw [w₃.other _ (by decide), w₂.gpr, w₁.gpr, h13, sext_ofNat (by omega_using [hG]), ← BitVec.ofNat_add]
    have e₂ : u₃.gpr .rax = BitVec.ofNat 64 35 := by rw [w₃.gpr]; decide
    rw [w₅.gpr, g₄, e₁, e₂, zf_eq (by omega_using [hi, hG]) (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_using [hi, hG]), Nat.mod_eq_of_lt (by decide)]
    by_cases c : 35 < i + V.G
    · rw [Nat.min_eq_right (Nat.le_of_lt c)]
      simp [show ¬ i + V.G < 35 by omega_using [c], show ¬ i + V.G = 35 by omega_using [c]]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt c)]
      by_cases c' : i + V.G = 35
      · simp [c']
      · simp [show i + V.G < 35 by omega_using [c, c']]
  · rw [w₅.other g h₂, g₄, w₃.other g h₁, w₂.other g h₂, w₁.other g h₂]
  · rw [w₅.mem, m₄, w₃.mem, w₂.mem, w₁.mem]
  · rw [w₅.rd, rd₄, w₃.rd, w₂.rd, w₁.rd]
  · rw [w₅.wr, wr₄, w₃.wr, w₂.wr, w₁.wr]

/-- A run of code that does not load MXCSR keeps its control bits. -/
theorem wp_ctl {c : Prog isa} {s : State} {Q : State → Prop} (hc : ctlOk c = true)
    (h : WP isa c s fun s' => ctl s'.mxcsr = ctl s.mxcsr → Q s') : WP isa c s Q := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq (Exec.ctl hc he)⟩

/-- A loop's rule that also says that the loop keeps MXCSR's control bits. -/
theorem outs_ok (H : Ok V) (hmx : ctlOk (.block V.out) = true) {δ i e : Nat} {m₁ : Mem} (R : Rows V σ S kp pkSeed a16 skSeed δ i m₁)
    (he : i < e) (heG : e ≤ i + V.G) (he35 : e ≤ 35) {t : State} (h : OInv V hE δ i e m₁ 0 t) :
    WP isa (.loop (.block V.out) .ne) t (OInv V hE δ i e m₁ (e - i)) := by
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ e - i ∧ OInv V hE δ i e m₁ (e - i - n) u)
    (fun n u hu => ?_) (e - i) t ⟨by omega_using [he], Nat.le_refl _, by rw [Nat.sub_self]; exact h⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  refine wp_ctl hmx (WP.mono (out_ok H R (by omega_using [h₁, h₂, heG]) (by omega_using [h₁, h₂]) he35 hu) fun u' ⟨hu', hzf⟩ hc => ?_)
  have hu' := hu' hc
  by_cases c : i + (e - i - n) + 1 = e
  · rw [show e - i - n + 1 = e - i by omega_using [c]] at hu'
    exact Or.inl ⟨by rw [eval_ne hzf, decide_eq_true c]; rfl, hu'⟩
  · refine Or.inr ⟨by rw [eval_ne hzf, decide_eq_false c]; rfl, n - 1, by omega_using [h₁],
      ⟨by omega_using [c, h₁, h₂], by omega_using [h₂], ?_⟩⟩
    rw [show e - i - (n - 1) = e - i - n + 1 by omega_using [h₁, h₂]]; exact hu'

/-- What the code of `V` does not do: load MXCSR, and use `rsp`. -/
structure NoMx (V : Vec) : Prop where
  prep : ctlOk (.block V.prep) = true
  lane : ctlOk (.block V.prepLane) = true
  step : ctlOk V.step.inline = true
  bound : ctlOk (.block V.bound) = true
  out : ctlOk (.block V.out) = true
  /-- Its calls can be inlined. -/
  inl : V.chains.InlineOk = true

theorem group_ok (H : Ok V) (N : NoMx V) {i : Nat} (hi : i < 35) {t : State} (h : ChainInv hE i t) :
    WP isa V.group.inline t fun u => ChainInv hE (min (i + V.G) 35) u ∧ u.zf = some (decide (min (i + V.G) 35 = 35)) := by
  have hG := rowsLen H
  unfold Vec.group
  simp only [Code.inline]
  refine WP.seq (wp_ctl N.prep (WP.mono (prep_ok H h.base h.r13) fun t₀ ⟨δ, p₀⟩ mx₀ => ?_))
  refine WP.seq (wp_ctl (ctlOk_loop_of N.lane) (WP.mono (lanes_ok H hi p₀) fun t₁ p₁ mx₁ => ?_))
  refine WP.seq (wp_ctl (ctlOk_loop_of N.step) (WP.mono (steps_ok H hi p₁) fun t₂ p₂ mx₂ => ?_))
  refine WP.seq (wp_ctl N.bound (WP.mono (bound_ok H hi p₂.r13) fun t₃ ⟨h10, g₃, m₃, rd₃, wr₃⟩ mx₃ => ?_))
  have hr8 : t₂.gpr .r8 = at' S δ := by rw [p₂.rdy.r8, p₂.base.rbx]
  have b₃ : Base hE t₃ := p₂.base.regs m₃ rd₃ wr₃ fun g hg => g₃ g (by rintro rfl; revert hg; decide) (by rintro rfl; revert hg; decide)
  have R : Rows V σ S kp pkSeed a16 skSeed δ i t₂.mem := by
    refine ⟨p₂.rdy.hδ, fun j hj => ?_, fun j hj hc => ?_⟩
    · have := p₂.vals j hj; rw [hr8] at this; exact this
    · have := p₂.caps j hj hc (hE.dig _ hc); rw [hr8] at this; exact this
  have o₀ : OInv V hE δ i (min (i + V.G) 35) t₂.mem 0 t₃ :=
    ⟨inv_scr h b₃ (mx₃.trans (mx₂.trans (mx₁.trans mx₀))) (by rw [g₃ _ (by decide) (by decide)]; exact p₂.r13) (by rw [m₃]; exact p₂.frame)
      (Nat.le_of_lt hi), by rw [g₃ _ (by decide) (by decide)]; exact hr8, h10, fun _ _ => by rw [m₃]⟩
  refine WP.seq (WP.mono (outs_ok H N.out R (by omega_using [hi, hG]) (Nat.min_le_left _ _) (Nat.min_le_right _ _) o₀) fun t₄ o₄ => ?_)
  have hinv := o₄.inv
  rw [show i + (min (i + V.G) 35 - i) = min (i + V.G) 35 by omega_using [hi]] at hinv
  refine wp_ctl rfl (WP.cons (s' := { t₄ with ymmHi := fun _ => 0, zmmHi := fun _ => 0 }) rfl (wp_cmpi fun t₅ g₅ m₅ rd₅ wr₅ _ zf₅ => WP.block_nil fun mx₅ => ?_))
  have ev : ∀ r, t₅.gpr r = t₄.gpr r := fun r => by rw [g₅]
  have m₅' : t₅.mem = t₄.mem := m₅
  refine ⟨inv_scr hinv (hinv.base.regs m₅' rd₅ wr₅ fun g _ => ev g) mx₅
    ((ev _).trans hinv.r13) (by rw [m₅']; exact Frame.refl _ _) (Nat.min_le_right _ _), ?_⟩
  rw [zf₅, ← g₅, ev, hinv.r13, show BitVec.signExtend 64 (BitVec.ofNat 32 Impl.SlhDsa.X86_64.WotsSha2.L.len) = BitVec.ofNat 64 35 from by decide,
    zf_eq (by omega_using []) (by decide)]

/-- The 35 chains, inlined. -/
theorem chains_ok (H : Ok V) (N : NoMx V) {t : State} (h : ChainInv hE 0 t) :
    WP isa (.loop V.group.inline .ne) t (ChainInv hE 35) := by
  have hG := rowsLen H
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ 35 ∧ ChainInv hE (35 - n) u)
    (fun n u hu => ?_) 35 t ⟨by decide, Nat.le_refl _, h⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  refine WP.mono (group_ok H N (by omega_using [h₁, h₂]) hu) fun u' ⟨hu', hzf⟩ => ?_
  by_cases c : min (35 - n + V.G) 35 = 35
  · rw [c] at hu'
    exact Or.inl ⟨by rw [eval_ne hzf, decide_eq_true c]; rfl, hu'⟩
  · refine Or.inr ⟨by rw [eval_ne hzf, decide_eq_false c]; rfl, 35 - min (35 - n + V.G) 35, by omega_using [h₁, h₂, hG],
      ⟨by omega_using [c], by omega_using [], ?_⟩⟩
    rw [show 35 - (35 - min (35 - n + V.G) 35) = min (35 - n + V.G) 35 by omega_using []]; exact hu'

/-! ## The whole function -/

/-- The return address of a call is in the stack below `sp`. -/
theorem hole_sub {k : Nat} (hk : 8 ≤ k) (hk' : k ≤ 16) {sp : Addr} : Region.Sub (hole sp) (below sp k) := fun x hx => by
  simp only [hole, Region.Contains] at hx ⊢; bv_omega

/-- What the return addresses of the calls of the block of SHA-256 leave of
the chains' result: they are in the stack that the chains may use. -/
theorem inv_patch {k : Nat} (hk : 8 ≤ k) (hk' : k ≤ 16) {hE : Entry sha2_128s k σ S sig kp idx pkSeed a16 skSeed} {b : State}
    (h : ChainInv hE 35 b) (hv : Mem) (un : Nat → BitVec 64) : ChainInv hE 35 (b.patch (hole (σ.gpr .rsp)) hv un) := by
  have hs : Region.Sub (hole (σ.gpr .rsp)) (below (σ.gpr .rsp) k) := hole_sub hk hk'
  have hf : Frame [hole (σ.gpr .rsp)] b.mem (b.patch (hole (σ.gpr .rsp)) hv un).mem := fun x hx =>
    State.patch_mem (hx _ (List.mem_singleton_self _))
  have dS : ∀ {a l : Nat}, a + l ≤ 65536 → ∀ r ∈ [hole (σ.gpr .rsp)], Region.Disjoint ⟨at' S a, l⟩ r := fun h r hr => by
    rw [List.mem_singleton.mp hr]
    exact ((hE.reg.stk_scr.sub_left hs).sub_right (Offset.sub_base S h)).symm
  refine ⟨h.base.ofFrame rfl rfl (fun _ _ => rfl) hf (fun r hr => ⟨below (σ.gpr .rsp) k, by simp [wch],
      by rw [List.mem_singleton.mp hr]; exact hs⟩) (dS (by decide)), h.mx, h.r13, fun j hj => (h.lanes j hj).frame hf (dS ?_) fun o _ ho => dS ?_,
    fun j hj i' hi' => ?_, fun i' hi' => ?_⟩
  · show 3296 + 128 * j + 16 + 20 + 4 ≤ _; omega_using [hj]
  · show 3808 + 2208 * j + 16 + o + 4 ≤ _; omega_using [hj, ho]
  · have hm := bm_fit sz hj hi'
    rw [laneB_eq, strideB_eq] at hm
    exact (bytesAt_frame hf (dS (by rw [laneB_eq]; omega_using [hm, hj])) (by decide)).trans (h.ends j hj i' hi')
  · refine Eq.trans (bytesAt_frame hf (fun r hr => ?_) (by decide)) (h.sigs i' hi')
    rw [List.mem_singleton.mp hr]
    exact ((hE.reg.stk_out.sub_left hs).sub_right (Offset.sub_base sig (by
      show i' * 16 + 16 ≤ 35 * 16; have : i' < 35 := hi'; omega_using [this]))).symm

/-- The code of the chains calls only the block of SHA-256. -/
theorem chains_inline (V : Vec) : V.chains.inline = .seq (.block (Wots.pro ++ Wots.setup L)) (.loop V.group.inline .ne) := rfl

/-- The regions of `wotsLeaves4` are away from the return address of a call. -/
theorem entry_clear {k : Nat} (hk : 8 ≤ k) (hk' : k ≤ 16) (hE : Entry sha2_128s k σ S sig kp idx pkSeed a16 skSeed) :
    Clear (hole (σ.gpr .rsp)) σ := fun r hr => by
  have hs : Region.Sub (hole (σ.gpr .rsp)) (below (σ.gpr .rsp) k) := hole_sub hk hk'
  rw [hE.reg.rd_eq, hE.reg.wr_eq] at hr
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact (hE.reg.stk_scr.sub_left hs).symm
  · exact (hE.reg.stk_out.sub_left hs).symm

/-- The chains, inlined. -/
theorem chainsI_ok (H : Ok V) (N : NoMx V) (hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed) :
    WP isa V.chains.inline σ (ChainInv hE 35) :=
  WP.seq (WP.mono (start_ok hE sz) fun _ h0 => chains_ok H N h0)

/-- The chains, called. -/
theorem chainsCall_ok (H : Ok V) (N : NoMx V) {k : Nat} (h8 : 8 ≤ k) (hk : k ≤ 16)
    (hE : Entry sha2_128s (8 + k) σ S sig kp idx pkSeed a16 skSeed) :
    WP isa (.call V.cname V.chains) σ (ChainInv hE 35) :=
  call_ok hE sz hk fun hE' => WP.mono (WP.of_inline N.inl (entry_clear h8 hk hE') (chainsI_ok H N hE'))
    fun _ ⟨_, hv, un, e, _, hb⟩ => by rw [e]; exact inv_patch h8 hk hb hv un

theorem wots_wp (hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed) (H : Ok V) (N : NoMx V)
    (T : Thash4Impl .sha2 16) (h8 : 8 ≤ T.stack) (name : String) (hs : stk = 8 + T.stack) :
    WP isa (V.wotsLeaves name T.code) σ (Wots4Post hE) := by
  subst hs
  refine WP.seq (WP.mono (chainsCall_ok H N h8 T.stack_le hE) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (leaves_ok hE sz T name rfl h₁) fun t₂ h₂ => ?_)
  exact end_ok hE sz h₁ h₂

theorem wots_correct (H : Ok V) (N : NoMx V) (T : Thash4Impl .sha2 16) (h8 : 8 ≤ T.stack) (name : String) :
    ∀ s, (wots4Contract sha2_128s (8 + T.stack)).pre s → ∃ t s', Exec isa (V.wotsLeaves name T.code) s t s' ∧
      abiPreserved s s' ∧ (wots4Contract sha2_128s (8 + T.stack)).post s s' :=
  correct_of_wp sz (by have := T.stack_le; omega_using [this]) fun hE => wots_wp hE H N T h8 name rfl

end VG.Proof.SlhDsa.X86_64.WotsSha2
