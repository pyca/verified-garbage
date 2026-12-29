module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsShakePrep
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx

/-!
# SLH-DSA (SHAKE) on x86-64: the results of a pair of chain indices

After the steps of a group, `out` takes one chain of the four key pairs at a
time from the states: the signature's value, and the chain ends to the lanes
`B`. A group takes `ChainInv` from its first chain to the one after its last
(`group_ok`), and the loop of the groups to the end (`chains_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsShake

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (Params)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout Wots.capture Wots.toB restoreRegs)
open VG.Impl.SlhDsa.X86_64.WotsShake
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.SlhDsa.X86_64.Wots4
open VG.Proof.SlhDsa.X86_64.WotsSha2 (frame_store frame3 wp_ctl readW_ext)

variable {p : Params} {stk : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}
variable {hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed}

/-! ## A chain's values to the messages of the lanes `A` -/

/-- Lane `k`'s message in `A`. -/
abbrev mR (p : Params) (S : Addr) (k : Nat) : Region := ⟨at' S (Layout.laneA k + p.n + 32), p.n⟩

theorem mR_laneR (S : Addr) (k : Nat) : Region.Sub (mR p S k) (laneR p S k) :=
  la_sub (S := S) (k := k) (o := 32) (l := p.n) (by decide) (by omega_using [])

/-- `toA`, after the words `done`. -/
structure TA (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) (c : Nat) (f : Nat → List Byte) (u₀ : State) (done : Nat → Nat → Prop)
    (u : State) : Prop where
  base : Base hE u
  gpr : ∀ g, g ≠ .rax → u.gpr g = u₀.gpr g
  words : ∀ k < 4, ∀ w < c, done k w → ∀ d < 8, u.mem (at' S (Layout.laneA k + p.n + 32 + 8 * w + d)) = (f k).getD (8 * w + d) 0
  frame : Frame ((List.range 4).map (mR p S)) u₀.mem u.mem

theorem TA.imp {c : Nat} {f : Nat → List Byte} {u₀ u : State} {d d' : Nat → Nat → Prop} (h : TA hE c f u₀ d u)
    (i : ∀ k < 4, ∀ w < c, d' k w → d k w) : TA hE c f u₀ d' u :=
  ⟨h.base, h.gpr, fun k hk w hw hd => h.words k hk w hw (i k hk w hw hd), h.frame⟩

/-- The messages of the lanes `A` are not in the states. -/
theorem mR_far {S : Addr} (hz : Sz p) {a l k : Nat} (hk : k < 4)
    (h : a + l ≤ 3296 ∨ 3808 ≤ a ∨ (∃ k' < 4, a + l ≤ 3296 + 128 * k' + p.n + 32 ∧ 3296 + 128 * k' ≤ a))
    (ha : a + l ≤ 65536) : Region.Disjoint ⟨at' S a, l⟩ (mR p S k) := by
  have hn := hz.n32
  exact Entry.dscr (by rw [laneA_eq]; rcases h with h | h | ⟨k', _, h, h'⟩ <;> omega) ha (by rw [laneA_eq]; omega_using [hk, hn])

theorem toA_ok (H : Ok p stk) {c : Nat} (hc : p.n = 8 * c) (hcw : nw (L p) = c) {f : Nat → List Byte} {r b : Nat} {u : State} (hb : Base hE u)
    (h8 : u.gpr .r8 = at' S b) (hin : ∀ k < 4, ∀ w < c, b + (32 * (r + w) + 8 * k) + 8 ≤ 1600)
    (hv : ∀ k < 4, ∀ w < c, ∀ d < 8, u.mem (at' S (b + (32 * (r + w) + 8 * k) + d)) = (f k).getD (8 * w + d) 0) :
    WP isa (.block (toA (L p) r)) u (TA hE c f u fun _ _ => True) := by
  have hz := H.sz
  have hn := hz.n32
  unfold toA
  rw [hcw]
  refine WP.mono (wp_range_flatMap (P := fun K => TA hE c f u fun k _ => k < K) 4
    ⟨hb, fun _ _ => rfl, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩ fun k hk v h => ?_)
    fun v h => h.imp fun k hk _ _ _ => hk
  refine WP.mono (wp_range_flatMap (P := fun W => TA hE c f u fun k' w => k' < k ∨ (k' = k ∧ w < W)) c
    (h.imp fun k' _ w _ c => by omega_using [c]) fun w hw v h => ?_) fun v h => h.imp fun k' _ w hw c => by omega_using [c, hw]
  have hi := hin k hk w hw
  have ea : v.ea (at_ .r8 (32 * (r + w) + 8 * k)) = at' S (b + (32 * (r + w) + 8 * k)) := by
    rw [WotsSha2.at_off, h.gpr _ (by decide), h8, Offset.add_add]
  have hA : Layout.laneA k + p.n + 32 + 8 * w + 8 ≤ 65536 := by rw [laneA_eq]; omega_using [hk, hw, hc, hn]
  refine wp_movm ea (hE.inScr' h.base.rd h.base.wr (by omega_using [hi])) fun v₁ w₁ => ?_
  have b₁ := h.base.regs w₁.mem w₁.rd w₁.wr fun g hg => w₁.other g (base_regs_ne hg)
  refine wp_store (a := at' S (Layout.laneA k + p.n + 32 + 8 * w)) (by
    rw [WotsSha2.at_off, b₁.rbx, show (L p).msgOff = p.n + 32 from rfl, ← Nat.add_assoc]) (hE.inScr b₁.wr hA) fun v₂ w₂ => WP.block_nil ?_
  -- The value read, which the writes before have left.
  have val : ∀ d < 8, (v₁.gpr .rax).extractLsb' (8 * d) 8 = (f k).getD (8 * w + d) 0 := fun d hd => by
    rw [w₁.gpr, readW_ext _ _ hd, Offset.add_add, ← hv k hk w hw d hd]
    have := h.frame.bytes (R := ⟨at' S (b + (32 * (r + w) + 8 * k) + d), 1⟩) (fun q hq => by
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hq
      exact mR_far hz (List.mem_range.mp hk') (Or.inl (by omega_using [hi, hd])) (by omega_using [hi, hd])) (by show 1 ≤ 2 ^ 64; decide) (i := 0)
      (by show 0 < 1; decide)
    simpa using this
  have hsub : Region.Sub ⟨at' S (Layout.laneA k + p.n + 32 + 8 * w), 8⟩ (mR p S k) := by
    rw [show at' S (Layout.laneA k + p.n + 32 + 8 * w) = at' S (Layout.laneA k + p.n + 32) + BitVec.ofNat 64 (8 * w) from (Offset.add_add ..).symm]
    exact Offset.sub_base _ (by omega_using [hw, hc])
  have fr : Frame [⟨at' S (Layout.laneA k + p.n + 32 + 8 * w), 8⟩] v.mem v₂.mem := by
    rw [w₂.mem, w₁.mem]; exact frame_store (n := 8) _ rfl
  refine ⟨b₁.ofFrame w₂.rd w₂.wr (fun g _ => by rw [w₂.gpr]) (by rw [w₁.mem]; exact fr) (fun q hq => ?_) (fun q hq => ?_),
    fun g hg => by rw [w₂.gpr, w₁.other g hg, h.gpr g hg], fun k' hk' w' hw' x d hd => ?_, h.frame.trans (fr.sub fun q hq => ?_)⟩
  · rw [List.mem_singleton.mp hq]
    obtain ⟨R, hR, hs⟩ := laneR_tail hz hk S sig kp (σ.gpr .rsp) stk
    exact ⟨R, hR, fun x hx => hs x (mR_laneR S k x (hsub x hx))⟩
  · rw [List.mem_singleton.mp hq]
    exact (laneR_save hz hk S).sub_right fun x hx => mR_laneR S k x (hsub x hx)
  · by_cases e : k' = k ∧ w' = w
    · rw [e.1, e.2, w₂.mem, show at' S (Layout.laneA k + p.n + 32 + 8 * w + d) = at' S (Layout.laneA k + p.n + 32 + 8 * w) + BitVec.ofNat 64 d from
        (Offset.add_add ..).symm, writeW_byte _ _ _ (by omega_using [hd]) (by decide)]
      exact val d hd
    · rw [byte_keep fr (by rw [laneA_eq, laneA_eq]; omega_using [e, hw, hw', hk, hk', hc, hn, hd]) hA
        (by rw [laneA_eq]; omega_using [hk', hw', hc, hn, hd])]
      exact h.words k' hk' w' hw' (by omega_using [x, e]) d hd
  · rw [List.mem_singleton.mp hq]
    exact ⟨mR p S k, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, hsub⟩

theorem TA.la {c : Nat} (hc : p.n = 8 * c) {f : Nat → List Byte} {u₀ u : State} (h : TA hE c f u₀ (fun _ _ => True) u) {k : Nat} (hk : k < 4)
    (hl : (f k).length = p.n) : la p u.mem S k 32 p.n = f k := by
  apply List.ext_getElem (by rw [bytesAt_length', hl])
  intro q h₁ h₂
  have hq : q < 8 * c := by rw [bytesAt_length'] at h₁; omega_using [h₁, hc]
  have := h.words k hk (q / 8) (by omega_using [hq]) trivial (q % 8) (by omega_using [])
  rw [Nat.add_assoc, Nat.div_add_mod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some] at this
  rw [← this]
  simp only [bytesAt, List.getElem_map, List.getElem_range]
  exact congrArg _ (Offset.add_add ..)

/-! ## One chain -/

/-- What `out` of chain `c` changes. -/
def OR (p : Params) (S sig : Addr) (c : Nat) : List Region :=
  (List.range 4).map (mR p S) ++ [⟨sig + BitVec.ofNat 64 (c * p.n), p.n⟩] ++ (List.range 4).map fun k => bR p S k c

/-- A region apart from what `out` changes. -/
theorem OR_disj {R : Region} {c : Nat} (h₁ : ∀ k < 4, Region.Disjoint R (mR p S k))
    (h₂ : Region.Disjoint R ⟨sig + BitVec.ofNat 64 (c * p.n), p.n⟩) (h₃ : ∀ k < 4, Region.Disjoint R (bR p S k c)) :
    ∀ r ∈ OR p S sig c, Region.Disjoint R r := by
  intro r hr
  simp only [OR, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
  rcases hr with (⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩
  · exact h₁ k hk
  · exact h₂
  · exact h₃ k hk

/-- After `g` chains of a group, from the memory `m₁` after `bound`. -/
structure OInv (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) (i e : Nat) (m₁ : Mem) (g : Nat) (u : State) : Prop where
  inv : ChainInv hE (i + g) u
  r8 : u.gpr .r8 = at' S (800 * g)
  r10 : u.gpr .r10 = BitVec.ofNat 64 e
  rows : ∀ o < 1600, u.mem (at' S o) = m₁ (at' S o)

theorem out_ok (H : Ok p stk) {c : Nat} (hcn : p.n = 8 * c) (hcw : nw (L p) = c) (c4 : c ≤ 4) {i e g : Nat} {m₁ : Mem}
    (R : Rows p σ S kp pkSeed a16 skSeed c i m₁) (hg : g < 2)
    (he : i + g < e) (hel : e ≤ p.len) {t : State} (h : OInv hE i e m₁ g t) :
    WP isa (.block (out (L p))) t fun u => (ctl u.mxcsr = ctl t.mxcsr → OInv hE i e m₁ (g + 1) u) ∧
      u.zf = some (decide (i + g + 1 = e)) := by
  have hz := H.sz
  have hn := hz.n32
  have hn16 := hz.n16
  have hll := hz.len
  have hc : i + g < p.len := by omega_using [he, hel]
  have hd16 : digitAt σ.mem S (i + g) < 16 := hE.dig _ hc
  have hfit : ∀ r < 12, ∀ k < 4, 800 * g + (32 * r + 8 * k) + 8 ≤ 1600 := fun r hr k hk => by omega_using [hr, hk, hg]
  have hrow : ∀ r k d, 800 * g + (32 * r + 8 * k) + d = oRow g r + 8 * k + d := fun r k d => by unfold oRow; omega_using []
  -- The pieces of memory that the code changes, apart.
  have mlow : ∀ o < 1600, ∀ r ∈ (List.range 4).map (mR p S), Region.Disjoint ⟨at' S o, 1⟩ r := fun o ho r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact mR_far hz (List.mem_range.mp hk) (Or.inl (by omega_using [ho])) (by omega_using [ho])
  have byte : ∀ {rs m m'}, Frame rs m m' → ∀ o, (∀ r ∈ rs, Region.Disjoint ⟨at' S o, 1⟩ r) → m' (at' S o) = m (at' S o) := fun hf o hd => by
    have := hf.bytes (R := ⟨at' S o, 1⟩) hd (by show 1 ≤ 2 ^ 64; decide) (i := 0) (by show 0 < 1; decide)
    simpa using this
  unfold out
  simp only [List.append_assoc]
  refine wp_movzx8 (a := at' S (Layout.oDigits + (i + g))) (ea_digit t h.inv.base.rbx h.inv.r13) (hE.inScr' h.inv.base.rd h.inv.base.wr
    (by rw [oDigits_eq]; omega_using [hc, hll, hn])) fun t₁ w₁ => ?_
  have b₁ : Base hE t₁ := h.inv.base.regs w₁.mem w₁.rd w₁.wr fun g hg => w₁.other g (by rintro rfl; revert hg; decide)
  have v14 : t₁.gpr .r14 = BitVec.ofNat 64 (digitAt σ.mem S (i + g)) := by
    rw [w₁.gpr, h.inv.base.digit hz hc]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, digitAt, BitVec.toNat_ofNat]
  rw [show ∀ l : List Instr, [].append l = l from fun _ => rfl]
  refine WP.block_append (WP.mono (toA_ok H hcn hcw (r := 8) (b := 800 * g) (f := fun k => cv p skSeed pkSeed a16 kp k (i + g) (digitAt σ.mem S (i + g))) b₁
    (by rw [w₁.other _ (by decide)]; exact h.r8) (fun k hk w hw => hfit _ (by omega_using [hw, c4]) k hk)
    fun k hk w hw d hd => by
      rw [w₁.mem, h.rows _ (by have := hfit (8 + w) (by omega_using [hw, c4]) k hk; omega_using [this, hd]), hrow]
      exact R.caps g hg hc w hw k hk d hd) fun t₂ T₂ => ?_)
  have la₂ : ∀ k < 4, la p t₂.mem S k 32 p.n = cv p skSeed pkSeed a16 kp k (i + g) (digitAt σ.mem S (i + g)) := fun k hk =>
    T₂.la hcn hk (cv_length H hE hk)
  refine WP.block_append (WP.mono (Wots4.capture_ok hE hz hc hd16 T₂.base (by rw [T₂.gpr _ (by decide), w₁.other _ (by decide)]; exact h.inv.r13)
    (by rw [T₂.gpr _ (by decide), v14]) la₂) fun t₃ ⟨b₃, g₃, s₃, f₃⟩ => ?_)
  have g₃' : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .rdi → r ≠ .r14 → t₃.gpr r = t.gpr r := fun r h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [g₃ r h₁ h₂ h₃ h₄ h₅, T₂.gpr r h₁, w₁.other r h₆]
  have rows₃ : ∀ o < 1600, t₃.mem (at' S o) = m₁ (at' S o) := fun o ho => by
    rw [byte f₃ o fun q hq => by rw [List.mem_singleton.mp hq]; exact scr_sig hE hc (by rw [oSigTmp_eq]; omega_using [ho]),
      byte T₂.frame o (mlow o ho), w₁.mem, h.rows o ho]
  refine WP.block_append (WP.mono (toA_ok H hcn hcw (r := 0) (b := 800 * g) (f := fun k => cv p skSeed pkSeed a16 kp k (i + g) 15) b₃
    (by rw [g₃' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.r8)
    (fun k hk w hw => hfit _ (by omega_using [hw, c4]) k hk)
    fun k hk w hw d hd => by
      rw [rows₃ _ (by have := hfit (0 + w) (by omega_using [hw, c4]) k hk; omega_using [this, hd]), hrow, Nat.zero_add]
      exact R.vals g hg w hw k hk d hd) fun t₄ T₄ => ?_)
  have la₄ : ∀ k < 4, la p t₄.mem S k 32 p.n = cv p skSeed pkSeed a16 kp k (i + g) 15 := fun k hk =>
    T₄.la hcn hk (cv_length H hE hk)
  have r13₄ : t₄.gpr .r13 = BitVec.ofNat 64 (i + g) := by
    rw [T₄.gpr _ (by decide), g₃' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.inv.r13
  refine toB_ok hE hz hc T₄.base r13₄ fun t₅ b₅ g₅ e₅ f₅ => ?_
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
  have fA : Frame ((List.range 4).map (mR p S)) t.mem t₂.mem := by rw [← w₁.mem]; exact T₂.frame
  have F : Frame (OR p S sig (i + g)) t.mem t₅.mem := by
    refine (frame3 (frame3 fA f₃ T₄.frame) (Frame.refl [] _) f₅).mono fun r hr => ?_
    simp only [OR, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with ((h | h) | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have mfar : ∀ {R : Region}, (∀ k < 4, Region.Disjoint R (mR p S k)) → ∀ r ∈ (List.range 4).map (mR p S), Region.Disjoint R r :=
    fun hR r hr => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr; exact hR k (List.mem_range.mp hk)
  have bfar : ∀ {R : Region}, (∀ k < 4, Region.Disjoint R (bR p S k (i + g))) →
      ∀ r ∈ (List.range 4).map (fun k => bR p S k (i + g)), Region.Disjoint R r :=
    fun hR r hr => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr; exact hR k (List.mem_range.mp hk)
  have smR : ∀ c < p.len, ∀ k < 4, Region.Disjoint ⟨sig + BitVec.ofNat 64 (c * p.n), p.n⟩ (mR p S k) := fun c hc k hk =>
    (scr_sig hE (i := c) (a := Layout.laneA k + p.n + 32) (l := p.n) hc (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])).symm
  refine ⟨fun hmx => ⟨⟨b₅.regs hm (by rw [rd₈, w₇.rd, w₆.rd]) (by rw [wr₈, w₇.wr, w₆.wr]) fun r hr => ?_, ?_, ?_, fun k hk => ?_,
    fun k hk i' hi' => ?_, fun i' hi' => ?_⟩, ?_, ?_, fun o ho => ?_⟩, ?_⟩
  · rw [g₈, w₇.other r (by rintro rfl; revert hr; decide), w₆.other r (by rintro rfl; revert hr; decide)]
  · exact hmx.trans h.inv.mx
  · rw [g₈, r13₇]
  · -- The lanes' fields.
    rw [hm]
    have hA : Layout.laneA k + p.n + 20 = 3296 + 128 * k + p.n + 20 := rfl
    have hB : ∀ o, Layout.laneB k + p.n + o = 3808 + 2208 * k + p.n + o := fun _ => rfl
    refine (h.inv.lanes k hk).frame F ?_ fun o ho₁ ho => ?_
    · refine OR_disj (fun k' hk' => ?_) (scr_sig hE hc (by rw [hA, oSigTmp_eq]; omega_using [hk, hn]))
        fun k' hk' => (bR_la hz hk' hc hk (o := 20) (l := 4) (by omega_using []) S).symm
      rw [hA]
      exact mR_far hz hk' (Or.inr (Or.inr ⟨k, hk, by omega_using [], by omega_using []⟩)) (by omega_using [hk, hn])
    · refine OR_disj (fun k' hk' => ?_) (scr_sig hE hc (by rw [hB, oSigTmp_eq]; omega_using [hk, ho, hn]))
        fun k' hk' => (bR_fB hz hk' hc hk ho₁ (by omega_using [ho]) S).symm
      rw [hB]
      exact mR_far hz hk' (Or.inr (Or.inl (by omega_using []))) (by omega_using [hk, ho, hn])
  · -- The ends of the chains.
    have hi'l : i' < p.len := by omega_using [hi', hc]
    rw [hm]
    by_cases c : i' = i + g
    · subst c; exact (e₅ k hk).trans (la₄ k hk)
    · refine Eq.trans ?_ (h.inv.ends k hk i' (by omega_using [hi', c]))
      have hf := bm_fit hz hk hi'l
      rw [laneB_eq, strideB_eq] at hf
      refine bytesAt_frame F (OR_disj (fun k' hk' => mR_far hz hk' (Or.inr (Or.inl ?_)) ?_) (bR_sig hE hz hk hi'l hc)
        fun k' hk' => bR_disj hz hk hi'l hk' hc (Or.inr c) S) (by omega_using [hn])
      · rw [laneB_eq]; omega_using []
      · rw [laneB_eq]; omega_using [hf, hk]
  · -- The signature's chains.
    rw [hm]
    by_cases c : i' = i + g
    · subst c
      have k₁ : sigC p t₅.mem sig (i + g) = sigC p t₃.mem sig (i + g) :=
        (bytesAt_frame f₅ (bfar fun k' hk' => (bR_sig hE hz hk' hc hc).symm) (by omega_using [hn])).trans
          (bytesAt_frame T₄.frame (mfar (smR _ hc)) (by omega_using [hn]))
      have k₂ : sigC p t₂.mem sig (i + g) = sigC p t.mem sig (i + g) := bytesAt_frame fA (mfar (smR _ hc)) (by omega_using [hn])
      rw [k₁, s₃, k₂, h.inv.sigs _ hc]
      by_cases hP : InR kp idx
      · rw [ite_eq_left ⟨hP, rfl⟩, ite_eq_left ⟨hP, by omega_using []⟩]
      · rw [ite_eq_right (fun x => hP x.1), ite_eq_right (fun x => hP x.1), ite_eq_right (fun x => hP x.1)]
    · have k₁ : sigC p t₅.mem sig i' = sigC p t.mem sig i' :=
        bytesAt_frame F (OR_disj (smR _ hi') (sig_AZ hE hz hc hi' c _ (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _))))))
          fun k' hk' => (bR_sig hE hz hk' hc hi').symm) (by omega_using [hn])
      rw [k₁, h.inv.sigs i' hi']
      by_cases hP : InR kp idx ∧ i' < i + g
      · rw [ite_eq_left hP, ite_eq_left ⟨hP.1, by omega_using [hP.2]⟩]
      · rw [ite_eq_right hP, ite_eq_right (fun x => hP ⟨x.1, by omega_using [x.2, c]⟩)]
  · rw [g₈, w₇.other _ (by decide), w₆.gpr, g₅ _ (by decide) (by decide), T₄.gpr _ (by decide),
      g₃' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.r8,
      show BitVec.signExtend 64 (800 : BitVec 32) = BitVec.ofNat 64 800 from by decide, Offset.add_add]; rfl
  · rw [g₈, r10₇]
  · rw [hm, ← h.rows o ho]
    refine byte F o (OR_disj (fun k hk => mR_far hz hk (Or.inl (by omega_using [ho])) (by omega_using [ho]))
      (scr_sig hE hc (by rw [oSigTmp_eq]; omega_using [ho])) fun k hk => ?_)
    have hf := bm_fit hz hk hc
    rw [laneB_eq, strideB_eq] at hf
    exact Entry.dscr (Or.inl (by rw [laneB_eq]; omega_using [ho])) (by omega_using [ho]) (by rw [laneB_eq]; omega_using [hf, hk])
  · rw [zf₈, r13₇, r10₇, zf_eq (by omega_using [hc, hll, hn]) (by omega_using [hel, hll, hn])]; rfl

/-! ## A group -/

/-- What the chains' vector code changes is apart from the fields and values of the lanes. -/
theorem gr_far (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) (H : Ok p stk) {a l : Nat}
    (h : (∃ k < 4, 3296 + 128 * k ≤ a ∧ a + l ≤ 3296 + 128 * k + p.n + 32) ∨ 3808 ≤ a) (ha : a + l ≤ 65536) :
    ∀ r ∈ GR p S (σ.gpr .rsp), Region.Disjoint ⟨at' S a, l⟩ r := fun r hr => by
  have hn := H.sz.n32
  have h₁ : 3296 ≤ a := by rcases h with ⟨k, _, h, _⟩ | h <;> omega
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr
  rcases hr with ((rfl | rfl) | ⟨k', hk', rfl⟩) | rfl
  · exact Offset.disjoint_base S (by omega_using [h₁]) (by omega_using [ha])
  · exact Entry.dscr (by omega_using [h₁]) ha (by decide)
  · exact Entry.dscr (by rcases h with ⟨k, _, h, _⟩ | h <;> omega) ha (by omega_using [hk', hn])
  · exact ((hE.dstk ha).sub_left (below_sub H.stk8 (Nat.lt_of_le_of_lt H.stk24 (by decide)))).symm

theorem gr_sig (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) (H : Ok p stk) {i : Nat} (hi : i < p.len) :
    ∀ r ∈ GR p S (σ.gpr .rsp), Region.Disjoint ⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩ r := fun r hr => by
  have hn := H.sz.n32
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr
  rcases hr with ((rfl | rfl) | ⟨k', hk', rfl⟩) | rfl
  · have := scr_sig hE (i := i) (a := 0) (l := 1600) hi (by decide)
    rw [show at' S 0 = S from BitVec.add_zero _] at this
    exact this.symm
  · exact (scr_sig hE hi (by decide)).symm
  · exact (scr_sig hE hi (by rw [oSigTmp_eq]; omega_using [hk', hn])).symm
  · have hl : i * p.n + p.n ≤ p.len * p.n := by
      have := Nat.mul_le_mul_right p.n (show i + 1 ≤ p.len by omega_using [hi]); rwa [Nat.add_mul, Nat.one_mul] at this
    exact ((hE.reg.stk_out.sub_left (below_sub H.stk8 (Nat.lt_of_le_of_lt H.stk24 (by decide)))).sub_right (Offset.sub_base sig hl)).symm

/-- `ChainInv` through what the chains' vector code changes. -/
theorem inv_gr (H : Ok p stk) {i : Nat} {t u : State} (h : ChainInv hE i t) (hb : Base hE u) (hmx : ctl u.mxcsr = ctl t.mxcsr)
    (h13 : u.gpr .r13 = BitVec.ofNat 64 i) (F : Frame (GR p S (σ.gpr .rsp)) t.mem u.mem) (hi : i ≤ p.len) : ChainInv hE i u := by
  have hn := H.sz.n32
  refine ⟨hb, hmx.trans h.mx, h13, fun k hk => (h.lanes k hk).frame F (gr_far hE H (Or.inl ⟨k, hk, ?_, ?_⟩) ?_) fun o _ ho => gr_far hE H (Or.inr ?_) ?_,
    fun k hk i' hi' => ?_, fun i' hi' => (bytesAt_frame F (gr_sig hE H hi') (by omega_using [hn])).trans (h.sigs i' hi')⟩
  · rw [laneA_eq]; omega_using []
  · rw [laneA_eq]; omega_using []
  · rw [laneA_eq]; omega_using [hk, hn]
  · rw [laneB_eq]; omega_using []
  · rw [laneB_eq]; omega_using [hk, ho, hn]
  · have hf := bm_fit H.sz hk (show i' < p.len from Nat.lt_of_lt_of_le hi' hi)
    rw [laneB_eq, strideB_eq] at hf
    exact (bytesAt_frame F (gr_far hE H (Or.inr (by rw [laneB_eq]; omega_using [])) (by rw [laneB_eq]; omega_using [hf, hk])) (by omega_using [hn])).trans
      (h.ends k hk i' hi')

/-- What the code does not do: load MXCSR. -/
structure NoMx (Λ : Layout) : Prop where
  prep : ctlOk (.block (prep Λ)) = true
  step : ctlOk (step Λ) = true
  bound : ctlOk (.block (bound Λ)) = true
  out : ctlOk (.block (out Λ)) = true

/-- The chains of a group, one after the other. -/
theorem outs_ok (H : Ok p stk) (hmx : ctlOk (.block (out (L p))) = true) {c : Nat} (hcn : p.n = 8 * c) (hcw : nw (L p) = c) (c4 : c ≤ 4)
    {i e : Nat} {m₁ : Mem} (R : Rows p σ S kp pkSeed a16 skSeed c i m₁) (he : i < e) (he2 : e ≤ i + 2) (hel : e ≤ p.len) {t : State}
    (h : OInv hE i e m₁ 0 t) : WP isa (.loop (.block (out (L p))) .ne) t (OInv hE i e m₁ (e - i)) := by
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ e - i ∧ OInv hE i e m₁ (e - i - n) u)
    (fun n u hu => ?_) (e - i) t ⟨by omega_using [he], Nat.le_refl _, by rw [Nat.sub_self]; exact h⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  refine wp_ctl hmx (WP.mono (out_ok H hcn hcw c4 R (by omega_using [h₁, h₂, he2]) (by omega_using [h₁, h₂]) hel hu) fun u' ⟨hu', hzf⟩ hc => ?_)
  have hu' := hu' hc
  by_cases x : i + (e - i - n) + 1 = e
  · rw [show e - i - n + 1 = e - i by omega_using [x]] at hu'
    exact Or.inl ⟨by rw [eval_ne hzf, decide_eq_true x]; rfl, hu'⟩
  · refine Or.inr ⟨by rw [eval_ne hzf, decide_eq_false x]; rfl, n - 1, by omega_using [h₁],
      ⟨by omega_using [x, h₁, h₂], by omega_using [h₂], ?_⟩⟩
    rw [show e - i - (n - 1) = e - i - n + 1 by omega_using [h₁, h₂]]; exact hu'

theorem group_ok (H : Ok p stk) (N : NoMx (L p)) {i : Nat} (hi : i < p.len) {t : State} (h : ChainInv hE i t) :
    WP isa (group (L p)) t fun u => ChainInv hE (min (i + 2) p.len) u ∧ u.zf = some (decide (min (i + 2) p.len = p.len)) := by
  obtain ⟨c, hcw, hcn, c2, c4⟩ := H.n
  have hn := H.sz.n32
  have hl := H.sz.len
  unfold group
  refine WP.seq (wp_ctl N.prep (WP.mono (prep_ok H hcn hcw c4 h.base h.r13) fun t₁ p₁ mx₁ => ?_))
  refine WP.seq (wp_ctl (ctlOk_loop_of N.step) (WP.mono (steps_ok H hcn hcw c2 c4 hi p₁) fun t₂ p₂ mx₂ => ?_))
  refine WP.seq (wp_ctl N.bound (WP.mono (bound_ok H hcw c4 hi p₂) fun t₃ ⟨b₃, h8, h13, h10, F₃, R⟩ mx₃ => ?_))
  have o₀ : OInv hE i (min (i + 2) p.len) t₃.mem 0 t₃ :=
    ⟨inv_gr H h b₃ (mx₃.trans (mx₂.trans mx₁)) h13 F₃ (Nat.le_of_lt hi), h8.trans (BitVec.add_zero _).symm, h10, fun _ _ => rfl⟩
  refine WP.seq (WP.mono (outs_ok H N.out hcn hcw c4 R (by omega_using [hi]) (Nat.min_le_left _ _) (Nat.min_le_right _ _) o₀) fun t₄ o₄ => ?_)
  have hinv := o₄.inv
  rw [show i + (min (i + 2) p.len - i) = min (i + 2) p.len by omega_using [hi]] at hinv
  refine wp_ctl rfl (WP.cons (s' := { t₄ with ymmHi := fun _ => 0, zmmHi := fun _ => 0 }) rfl (wp_cmpi fun t₅ g₅ m₅ rd₅ wr₅ zf₅ => WP.block_nil fun mx₅ => ?_))
  have ev : ∀ r, t₅.gpr r = t₄.gpr r := fun r => by rw [g₅]
  have m₅' : t₅.mem = t₄.mem := m₅
  refine ⟨inv_gr H hinv (hinv.base.regs m₅' rd₅ wr₅ fun g _ => ev g) mx₅
    ((ev _).trans hinv.r13) (by rw [m₅']; exact Frame.refl _ _) (Nat.min_le_right _ _), ?_⟩
  rw [zf₅, ← g₅, ev, hinv.r13, sext_ofNat (show p.len < 2 ^ 31 by omega_using [hl, hn]), zf_eq (by omega_using [hl, hn]) (by omega_using [hl, hn])]

/-- All the chains. -/
theorem chains_ok (H : Ok p stk) (N : NoMx (L p)) {t : State} (h : ChainInv hE 0 t) :
    WP isa (.loop (group (L p)) .ne) t (ChainInv hE p.len) := by
  have hl := H.sz.len
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ p.len ∧ ChainInv hE (p.len - n) u)
    (fun n u hu => ?_) p.len t ⟨by omega_using [hl], Nat.le_refl _, by rw [Nat.sub_self]; exact h⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  refine WP.mono (group_ok H N (by omega_using [h₁, h₂]) hu) fun u' ⟨hu', hzf⟩ => ?_
  by_cases c : min (p.len - n + 2) p.len = p.len
  · rw [c] at hu'
    exact Or.inl ⟨by rw [eval_ne hzf, decide_eq_true c]; rfl, hu'⟩
  · refine Or.inr ⟨by rw [eval_ne hzf, decide_eq_false c]; rfl, p.len - min (p.len - n + 2) p.len, by omega_using [h₁, h₂],
      ⟨by omega_using [c], by omega_using [], ?_⟩⟩
    rw [show p.len - (p.len - min (p.len - n + 2) p.len) = min (p.len - n + 2) p.len by omega_using []]; exact hu'

/-! ## The whole function -/

theorem wots_wp (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) (H : Ok p stk) (N : NoMx (L p))
    (T : Thash4Impl p.family p.n) (name : String) (hs : stk = 8 + T.stack) :
    WP isa (wotsLeaves8 (L p) name T.code) σ (Wots4Post hE) := by
  refine WP.seq (WP.mono (start_ok hE H.sz) fun t₀ h₀ => ?_)
  refine WP.seq (WP.mono (chains_ok H N h₀) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (leaves_ok hE H.sz T name hs h₁) fun t₂ h₂ => ?_)
  exact end_ok hE H.sz h₁ h₂

theorem ok_of (hz : Sz p) (hf : p.family = .shake) (T : Thash4Impl p.family p.n) : Ok p (8 + T.stack) :=
  ⟨hz, hf, by omega_using [], by have := T.stack_le; omega_using [this]⟩

theorem wots_correct (hz : Sz p) (hf : p.family = .shake) (N : NoMx (L p)) (T : Thash4Impl p.family p.n) (name : String) :
    ∀ s, (wots4Contract p (8 + T.stack)).pre s → ∃ t s', Exec isa (wotsLeaves8 (L p) name T.code) s t s' ∧
      abiPreserved s s' ∧ (wots4Contract p (8 + T.stack)).post s s' :=
  correct_of_wp hz (by have := T.stack_le; omega_using [this]) fun hE => wots_wp hE (ok_of hz hf T) N T name rfl

end VG.Proof.SlhDsa.X86_64.WotsShake
