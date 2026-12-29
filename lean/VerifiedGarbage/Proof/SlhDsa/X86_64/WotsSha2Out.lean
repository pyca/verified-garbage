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
open VG.Impl.SlhDsa.X86_64 (Layout Wots.start)
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Spec.Sha256 (Word wordBytes)
open VG.Proof.SlhDsa.X86_64.Wots4

variable {V : Vec} {stk : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}
variable {hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed}

/-! ## A lane's value to its message in `B` -/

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

/-- `Vec.toB` of lane `k`, after `W` words. -/
structure TB (hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed) (k i : Nat) (f : Nat → Word) (u₀ : State) (W : Nat) (u : State) :
    Prop where
  base : Base hE u
  gpr : ∀ g, g ≠ .rax → u.gpr g = u₀.gpr g
  words : ∀ w < W, u.mem.readW (at' S (Layout.laneB k + 48 + i * 16 + 4 * w)) 32 = bswap32 (f w)
  frame : Frame [bR sha2_128s S k i] u₀.mem u.mem

theorem toB_ok {f : Nat → Word} {k i r b : Nat} (hk : k < 4) (hi : i < 35) {u : State} (hb : Base hE u) (h8 : u.gpr .r8 = at' S b)
    (h14 : u.gpr .r14 = at' S (i * 16 + 2208 * k)) (hin : ∀ w < 4, b + V.at (r + w) 0 + 4 ≤ 1600)
    (hv : ∀ w < 4, u.mem.readW (at' S (b + V.at (r + w) 0)) 32 = f (r + w)) :
    WP isa (.block (V.toB r)) u fun u' => PutB hE k i (vb f r) u u' ∧ u'.gpr .r8 = u.gpr .r8 := by
  have hB : Layout.laneB k = 3808 + 2208 * k := laneB_eq k
  unfold Vec.toB
  refine WP.mono (wp_range_flatMap (P := TB hE k i (fun w => f (r + w)) u) 4
    ⟨hb, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩ fun w hw t h => ?_)
    fun t h => ⟨⟨h.base, fun g h₁ _ => h.gpr g h₁, bytes_of_words fun w hw => (congrArg (fun a => t.mem.readW a 32) (Offset.add_add ..)).trans (h.words w hw), h.frame⟩, h.gpr _ (by decide)⟩
  have hi' := hin w hw
  have ea : t.ea (at_ .r8 (V.at (r + w) 0)) = at' S (b + V.at (r + w) 0) := by
    rw [at_off, h.gpr _ (by decide), h8, Offset.add_add]
  have hA : Layout.laneB k + 48 + i * 16 + 4 * w + 4 ≤ 65536 := by rw [hB]; omega_using [hk, hw, hi]
  refine wp_mov32m ea (hE.inScr' h.base.rd h.base.wr (by omega_using [hi'])) fun t₁ w₁ => wp_bswap32 fun t₂ w₂ => ?_
  have g₂ : ∀ g, g ≠ .rax → t₂.gpr g = t.gpr g := fun g hg => by rw [w₂.other g hg, w₁.other g hg]
  have b₂ := (h.base.regs w₁.mem w₁.rd w₁.wr fun g hg => w₁.other g (base_regs_ne hg)).regs w₂.mem w₂.rd w₂.wr
    fun g hg => w₂.other g (base_regs_ne hg)
  refine wp_store32 (a := at' S (Layout.laneB k + 48 + i * 16 + 4 * w)) (by
    rw [at_off, g₂ _ (by decide), h.gpr _ (by decide), h14, Offset.add_add, ← Nat.add_assoc]
    exact congrArg (fun o => at' S (o + 4 * w)) (offP 16 i k)) (hE.inScr b₂.wr hA) fun t₃ w₃ => WP.block_nil ?_
  have hm₂ : t₂.mem = t.mem := by rw [w₂.mem, w₁.mem]
  -- The value read, which the writes before have left.
  have val : (t₂.gpr .rax).setWidth 32 = bswap32 (f (r + w)) := by
    rw [w₂.gpr, w₁.gpr, trunc_id, trunc_id, ← hv w hw]
    refine congrArg _ (h.frame.readW (r := ⟨at' S (b + V.at (r + w) 0), 4⟩) (by simp [Region.Contains]) (fun q hq => ?_) (by decide))
    rw [List.mem_singleton.mp hq]
    exact Entry.dscr (Or.inl (by rw [hB]; omega_using [hi'])) (by omega_using [hi']) (by
      show Layout.laneB k + 16 + 32 + i * 16 + 16 ≤ 65536; rw [hB]; omega_using [hk, hi])
  have hsub : Region.Sub ⟨at' S (Layout.laneB k + 48 + i * 16 + 4 * w), 4⟩ (bR sha2_128s S k i) := by
    rw [show at' S (Layout.laneB k + 48 + i * 16 + 4 * w) = at' S (Layout.laneB k + 48 + i * 16) + BitVec.ofNat 64 (4 * w) from
      (Offset.add_add ..).symm]
    exact Offset.sub_base _ (by show 4 * w + 4 ≤ 16; omega_using [hw])
  have fr : Frame [⟨at' S (Layout.laneB k + 48 + i * 16 + 4 * w), 4⟩] t.mem t₃.mem := by
    rw [w₃.mem, hm₂]; exact frame_store (n := 4) _ rfl
  refine ⟨b₂.ofFrame w₃.rd w₃.wr (fun g _ => by rw [w₃.gpr]) (by rw [hm₂]; exact fr) (fun q hq => ?_) (fun q hq => ?_),
    fun g hg => by rw [w₃.gpr, g₂ g hg, h.gpr g hg], fun w' hw' => ?_, h.frame.trans (fr.sub fun q hq => ?_)⟩
  · rw [List.mem_singleton.mp hq]
    obtain ⟨R, hR, hs⟩ := bR_wch (p := sha2_128s) sz hk hi S sig kp (σ.gpr .rsp) stk
    exact ⟨R, hR, fun x hx => hs x (hsub x hx)⟩
  · rw [List.mem_singleton.mp hq]
    exact Entry.dscr (Or.inl (by rw [hB]; omega_using [])) (by decide) hA
  · rw [w₃.mem, hm₂]
    by_cases e : w' = w
    · rw [e, val]; exact Mem.readW_writeW_self32 _ _ _
    · rw [Mem.readW_writeW_sep (Offset.sep S (by omega_using [e]) (by rw [hB]; omega_using [hk, hw', hw, hi])
        (by rw [hB]; omega_using [hk, hw, hi])) (by decide)]
      exact h.words w' (by omega_using [hw', e])
  · rw [List.mem_singleton.mp hq]
    exact ⟨_, List.mem_singleton_self _, hsub⟩

/-! ## One chain -/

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

theorem out_ok (H : Ok V) {δ i e g : Nat} {m₁ : Mem} (R : Rows V σ S kp pkSeed a16 skSeed δ i m₁) (hg : g < V.G)
    (he : i + g < e) (he35 : e ≤ 35) {t : State} (h : OInv V hE δ i e m₁ g t) :
    WP isa V.out t fun u => (ctl u.mxcsr = ctl t.mxcsr → OInv V hE δ i e m₁ (g + 1) u) ∧
      u.zf = some (decide (i + g + 1 = e)) := by
  have hrl := rows_le H
  have hδ := R.hδ
  have hc : i + g < 35 := by omega_using [he, he35]
  have hj : ∀ k < 4, 4 * g + k < 4 * V.G := fun k hk => by omega_using [hk, hg]
  have hj4 : ∀ k < 4, (4 * g + k) % 4 = k ∧ (4 * g + k) / 4 = g := fun k hk => by omega_using [hk]
  have hat : ∀ r k, δ + 16 * g + 4 * k + V.at r 0 = δ + V.at r (4 * g + k) := fun r k => by
    unfold Vec.at; omega_using []
  have hfit : ∀ r < 24, ∀ k < 4, δ + 16 * g + 4 * k + V.at r 0 + 4 ≤ 1600 := fun r hr k hk => by
    rw [hat r k]; have := at_lt H hr (hj k hk); omega_using [this, hrl, hδ]
  have hw : ∀ r < 24, ∀ k < 4, m₁.readW (at' S (δ + 16 * g + 4 * k + V.at r 0)) 32 = col V (at' S δ) m₁ (4 * g + k) r := fun r hr k hk => by
    rw [hat r k]; unfold col rowW; rw [Offset.add_add]
  have low : ∀ {m m' : Mem}, (∀ o < 1600, m' (at' S o) = m (at' S o)) → ∀ o, o + 4 ≤ 1600 → m'.readW (at' S o) 32 = m.readW (at' S o) 32 :=
    fun {m m'} hl o ho => by
      have e : ∀ d < 4, m' (at' S o + BitVec.ofNat 64 d) = m (at' S o + BitVec.ofNat 64 d) := fun d hd => by
        rw [Offset.add_add]; exact hl _ (by omega_using [ho, hd])
      exact Mem.readW_congr e
  refine WP.seq (WP.mono (outLanes_ok hE sz (c := i + g) (b := δ + 16 * g) (dr := 4) hc h.inv.base h.inv.r13 h.r8 (fun k hk u hb h8 h14 hl => ?_)
    fun k hk u hb h8 h14 hl => ?_) fun u o => ?_)
  · refine WP.mono (toB_ok (f := col V (at' S δ) m₁ (4 * g + k)) (r := 16) hk hc hb h8 h14 (fun w hw => hfit _ (by omega_using [hw]) k hk)
      fun w hw' => ?_) fun u' ⟨p, r8⟩ => ⟨?_, ?_⟩
    · have := hfit (16 + w) (by omega_using [hw']) k hk
      rw [low hl _ this, h.rows _ this]; exact hw _ (by omega_using [hw']) k hk
    · have := R.caps _ (hj k hk) (by rw [(hj4 k hk).2]; exact hc)
      rw [(hj4 k hk).1, (hj4 k hk).2] at this
      rw [← this]; exact p
    · exact r8.trans h8
  · refine WP.block_append (WP.mono (toB_ok (f := col V (at' S δ) m₁ (4 * g + k)) (r := 0) hk hc hb h8 h14
      (fun w hw => hfit _ (by omega_using [hw]) k hk) fun w hw' => ?_) fun u' ⟨p, r8⟩ => wp_addi fun u₂ w₂ => WP.block_nil ⟨?_, ?_⟩)
    · have := hfit (0 + w) (by omega_using [hw']) k hk
      rw [low hl _ this, h.rows _ this]; exact hw _ (by omega_using [hw']) k hk
    · have := R.vals _ (hj k hk)
      rw [(hj4 k hk).1, (hj4 k hk).2] at this
      rw [← this]
      exact ⟨p.base.upd w₂ (by decide), fun g h₁ h₂ => by rw [w₂.other g h₂, p.gpr g h₁ h₂], by rw [w₂.mem]; exact p.val,
        by rw [w₂.mem]; exact p.frame⟩
    · rw [w₂.gpr, r8, h8]; exact next_at S (by decide) _ k
  · refine wp_addi fun u₂ w₂ => wp_cmp fun u₃ g₃ m₃ rd₃ wr₃ _ _ zf₃ => WP.block_nil ?_
    have hm : u₃.mem = u.mem := by rw [m₃, w₂.mem]
    have r13₂ : u₂.gpr .r13 = BitVec.ofNat 64 (i + (g + 1)) := by
      rw [w₂.gpr, o.r13, h.inv.r13, sx1, ← BitVec.ofNat_add]; rfl
    have r10₂ : u₂.gpr .r10 = BitVec.ofNat 64 e := by rw [w₂.other _ (by decide), o.r10, h.r10]
    refine ⟨fun hmx => ⟨h.inv.out sz hc o ((o.base.upd w₂ (by decide)).regs m₃ rd₃ wr₃ fun g _ => by rw [g₃]) hm hmx
      (by rw [g₃]; exact r13₂), ?_, by rw [g₃, r10₂], fun x hx => ?_⟩, ?_⟩
    · rw [g₃, w₂.other _ (by decide), o.r8]; rfl
    · rw [hm, low (OR_low hE sz hc o.fr) x hx, h.rows x hx]
    · rw [zf₃, r13₂, r10₂, zf_eq (by omega_using [hc]) (by omega_using [he35])]; rfl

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
theorem outs_ok (H : Ok V) (hmx : ctlOk V.out = true) {δ i e : Nat} {m₁ : Mem} (R : Rows V σ S kp pkSeed a16 skSeed δ i m₁)
    (he : i < e) (heG : e ≤ i + V.G) (he35 : e ≤ 35) {t : State} (h : OInv V hE δ i e m₁ 0 t) :
    WP isa (.loop V.out .ne) t (OInv V hE δ i e m₁ (e - i)) := by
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
  out : ctlOk V.out = true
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
theorem chains_inline (V : Vec) : V.chains.inline = .seq (Wots.start L) (.loop V.group.inline .ne) := rfl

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
