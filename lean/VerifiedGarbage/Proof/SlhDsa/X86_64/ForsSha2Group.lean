module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsSha2Step
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Out
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the scalar code around the hashes of a group, apart from the hashes' proof.

/-!
# SLH-DSA (SHA2) on x86-64: a group of FORS leaves

`fpro_ok` is the code before the groups; `fgroup_ok` takes the invariant
between groups (`GI`) over one, and `groups_ok` over all of them.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (sha2_128s)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Spec.Sha256 (Word)
open VG.Proof.SlhDsa.X86_64.Wots4 (zf_eq sext_ofNat eval_ne wp_range_flatMap)
open VG.Proof.SlhDsa.X86_64.Levels (in_scr in_scr')
open Ver (VB vtmp vrw count_wp dl head_ok tree8)

variable {V : Vec} {C : Ctx} {δ : Nat} {u : State}

theorem one64 : BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 := by decide

/-! ## The lanes -/

/-- The seed, in every lane. -/
theorem seeds_ok (H : Ok V) (F : From C) {x : Nat} (hx : x ≤ 512) (h : GI V C δ 6 x x x u) :
    WP isa (.block ((List.range 4).flatMap V.prepSeed ++ ([.mov32 .r10 (.imm 0)] : List Instr))) u (PL V C δ x 0) := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (P := fun n v => GI V C δ 6 x x x v ∧ ∀ w < n, ∀ j < 4 * V.G, rw' V v w j = seedW C.sk w) 4
    ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩ fun n hn v ⟨g, s⟩ => ?_) fun v ⟨g, s⟩ => ?_
  · refine WP.mono (seed_ok H hn g.k.rdy (g.k.bx F) (in_scr' (g.k.hw F) (by omega_using [hn])) (g.k.sk F)) fun v' ⟨e, _, R⟩ =>
      ⟨g.step H F hx (fun r hr => e.gpr r fun c => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at c ⊢; rcases c with c | c | c <;> simp [c])) e.rd e.wr e.frame
        (fun k hk => (R 23 (by decide) k (Nat.lt_of_lt_of_le hk hG) fun _ => hk).trans (ite_eq_right (by omega_using [hn])))
        fun r h₁ h₂ j hj => (R r (by omega_using [h₂]) j hj (by omega_using [h₂])).trans (ite_eq_right (by omega_using [h₁, hn])),
        fun w hw j hj => ?_⟩
    rw [R w (by omega_using [hw, hn]) j hj (by omega_using [hw, hn])]
    by_cases c : w = n
    · rw [ite_eq_left c, c]
    · rw [ite_eq_right c]; exact s w (by omega_using [hw, c]) j hj
  · exact wp_mov32i fun v₁ w₁ => WP.block_nil ⟨g.upd H F hx w₁ (by decide), w₁.gpr, fun w hw j hj => (vrw w₁ (by decide) _ _).trans (s w hw j hj),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- A lane's leaf. -/
theorem fprepLane_ok (H : Ok V) (F : From C) {x n : Nat} (hx : x ≤ 512) (hn : n < 4 * V.G) (h : PL V C δ x n u) :
    WP isa (.block V.fprepLane) u fun u' => PL V C δ x (n + 1) u' ∧ u'.zf = some (decide (n + 1 = 4 * V.G)) := by
  have hG : 4 * V.G ≤ 16 := by have := rowsLen H; omega_using [this]
  have tr : ∀ {v : State}, v.gpr .r11 = u.gpr .r11 → (v.gpr .r11).setWidth 32 = BitVec.ofNat 32 (C.V4 + C.U2 + x + n) := fun e => by
    rw [e, h.gi.r11, BitVec.setWidth_ofNat_of_le (by decide), Nat.add_assoc _ x n]
  unfold Vec.fprepLane
  refine wp_rowSetAt H h.gi.k.rdy (r := 21) (j := n) (by decide) hn (ea_lane _ _ h.r10) fun u₁ e₁ => ?_
  have g₁ := h.gi.same H F hx e₁ (.inl rfl)
  refine wp_rowSetAt H g₁.k.rdy (r := 22) (j := n) (by decide) hn (ea_lane _ _ (by rw [e₁.gpr]; exact h.r10)) fun u₂ e₂ => ?_
  have g₂ := g₁.same H F hx e₂ (.inr rfl)
  rw [tr rfl] at e₁
  rw [tr (by rw [e₁.gpr])] at e₂
  refine wp_addi fun u₃ w₃ => ?_
  have x₃ : u₃.gpr .r11 = BitVec.ofNat 64 (C.V4 + C.U2 + (x + (n + 1))) := by
    rw [w₃.gpr, g₂.r11, one64, ← BitVec.ofNat_add]; rfl
  have R₃ : ∀ r l, rw' V u₃ r l = rw' V u₂ r l := vrw w₃ (by decide)
  have g₃ : GI V C δ 6 (x + (n + 1)) x x u₃ :=
    ⟨g₂.k.step H F (fun r hr => w₃.other r fun e => by subst e; revert hr; decide) w₃.rd w₃.wr (by rw [w₃.mem]; exact Frame.refl _ _)
      ((R₃ _ _).trans g₂.k.w2) (fun _ _ _ => R₃ _ _) fun _ _ => R₃ _ _, fun j hj => (vb_congr fun k _ => R₃ (16 + k) j).trans (g₂.cap j hj),
      by rw [w₃.mem]; exact g₂.nd, (w₃.other _ (by decide)).trans g₂.rsi, x₃⟩
  refine wp_addi fun u₄ w₄ => wp_cmpi fun u₅ g₅ m₅ rd₅ wr₅ _ z₅ => WP.block_nil ?_
  have t₄ : u₄.gpr .r10 = BitVec.ofNat 64 (n + 1) := by
    rw [w₄.gpr, w₃.other _ (by decide), e₂.gpr, e₁.gpr, h.r10, one64, ← BitVec.ofNat_add]
  have R : ∀ r < 24, ∀ l < 4 * V.G, rw' V u₅ r l = if r = 22 ∧ l = n then BitVec.ofNat 32 (C.V4 + C.U2 + x + n) else
      if r = 21 ∧ l = n then BitVec.ofNat 32 (C.V4 + C.U2 + x + n) else rw' V u r l := fun r hr l hl => by
    have q₅ : rw' V u₅ r l = rw' V u₄ r l := by unfold rw'; rw [g₅, m₅]
    rw [q₅, vrw w₄ (by decide), R₃, e₂.rw' hr hl, e₁.rw' hr hl]
  refine ⟨⟨(g₃.upd H F hx w₄ (by decide)).flg g₅ m₅ rd₅ wr₅, by rw [g₅, t₄], fun w hw j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · rw [R w (by omega_using [hw]) j hj, ite_eq_right (by omega_using [hw]), ite_eq_right (by omega_using [hw])]; exact h.seed w hw j hj
  · rw [R 21 (by decide) j (by omega_using [hj, hn]), ite_eq_right (by omega_using [])]
    by_cases c : j = n
    · rw [ite_eq_left ⟨rfl, c⟩, c]
    · rw [ite_eq_right (fun e => c e.2)]; exact h.adr j (by omega_using [hj, c])
  · rw [R 22 (by decide) j (by omega_using [hj, hn])]
    by_cases c : j = n
    · rw [ite_eq_left ⟨rfl, c⟩, c]
    · rw [ite_eq_right (fun e => c e.2), ite_eq_right (by omega_using [])]; exact h.ix j (by omega_using [hj, c])
  · rw [z₅, t₄, sext_ofNat (by omega_using [hG]), zf_eq (by omega_using [hn, hG]) (by omega_using [hG])]

/-! ## The nodes -/

/-- After the leaves of the lanes below `n`. -/
structure NL (V : Vec) (C : Ctx) (δ x n : Nat) (u : State) : Prop where
  gi : GI V C δ 6 (x + 4 * V.G) (x + 4 * V.G) (x + n) u
  r10 : u.gpr .r10 = BitVec.ofNat 64 n
  vals : ∀ j < 4 * V.G, vb (col V (u.gpr .r8) u.mem j) 0 = C.lv (C.V4 + C.U2 + x + j)

theorem ea_leaf (F : From C) {ty a c n w : Nat} (h : GI V C δ ty a c n u) : u.ea (leafOp w) = at' C.S (12640 + n * 16) + BitVec.ofNat 64 (4 * w) := by
  have e : BitVec.ofInt 64 ((Layout.oN + 4 * w : Nat) : Int) = BitVec.ofNat 64 (12640 + 4 * w) := BitVec.ofInt_natCast ..
  simp only [State.ea, leafOp, h.k.bx F, h.rsi, e, BitVec.mul_one]
  rw [Offset.add_add, Offset.add_add]
  exact congrArg _ (congrArg _ (by omega_using []))

/-- A lane's leaf to its node. -/
theorem foutLane_ok (H : Ok V) (F : From C) {x n : Nat} (hx : x + 4 * V.G ≤ 512) (hn : n < 4 * V.G) (h : NL V C δ x n u) :
    WP isa (.block V.foutLane) u fun u' => NL V C δ x (n + 1) u' ∧ u'.zf = some (decide (n + 1 = 4 * V.G)) := by
  have hG : 4 * V.G ≤ 16 := by have := rowsLen H; omega_using [this]
  have hxn : x + n < 512 := by omega_using [hx, hn]
  let R₀ : Region := ⟨at' C.S (12640 + (x + n) * 16), 16⟩
  have sub : Region.Sub R₀ (nR C.S) := Offset.sub C.S (by omega_using []) (by omega_using [hxn])
  unfold Vec.foutLane
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (P := fun K v => K = K ∧ Lvs.K V C δ 6 v ∧ (∀ g, g ≠ .rax → v.gpr g = u.gpr g) ∧
    (∀ r < 24, ∀ l < 4 * V.G, rw' V v r l = rw' V u r l) ∧ Frame [R₀] u.mem v.mem ∧
    ∀ w < K, v.mem.readW (at' C.S (12640 + (x + n) * 16) + BitVec.ofNat 64 (4 * w)) 32 = bswap32 (rw' V u (0 + w) n)) 4
    ⟨rfl, h.gi.k, fun _ _ => rfl, fun _ _ _ _ => rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun w hw v ⟨_, p, g, R, f, W⟩ => ?_) fun u₃ ⟨_, p₃, g₃, R₃, f₃, W₃⟩ => ?_
  · refine wp_mov32m (ea_lane v w ((g _ (by decide)).trans h.r10)) (inRegions_rw (p.rdy.row H (at_lt H (by omega_using [hw]) hn)))
      fun v₁ w₁ => wp_bswap32 fun v₂ w₂ => ?_
    have g' : ∀ g, g ≠ .rax → v₂.gpr g = u.gpr g := fun q hq => by rw [w₂.other q hq, w₁.other q hq, g q hq]
    have m' : v₂.mem = v.mem := by rw [w₂.mem, w₁.mem]
    have q₂ : ∀ r l, rw' V v₂ r l = rw' V v r l := fun r l => by rw [vrw w₂ (by decide), vrw w₁ (by decide)]
    have p' : Lvs.K V C δ 6 v₂ := p.step H F (fun r hr => by
        have : r ≠ .rax := fun e => ltmp_k hr (by rw [e]; decide)
        rw [w₂.other r this, w₁.other r this]) (w₂.rd.trans w₁.rd) (w₂.wr.trans w₁.wr) (by rw [m']; exact Frame.refl _ _)
      ((q₂ _ _).trans p.w2) (fun _ _ _ => q₂ _ _) fun _ _ => q₂ _ _
    have hx' : (v₂.gpr .rax).setWidth 32 = bswap32 (rw' V u (0 + w) n) := by
      rw [w₂.gpr, w₁.gpr, trunc_id, trunc_id, Nat.zero_add]; exact congrArg _ (R w (by omega_using [hw]) n hn)
    have ea : v₂.ea (leafOp w) = at' C.S (12640 + (x + n) * 16) + BitVec.ofNat 64 (4 * w) := by
      have : v₂.ea (leafOp w) = u.ea (leafOp w) := by
        show v₂.gpr .rbx + v₂.gpr .rsi * _ + _ = u.gpr .rbx + u.gpr .rsi * _ + _
        rw [g' _ (by decide), g' _ (by decide)]
      rw [this]; exact ea_leaf F h.gi
    refine wp_store32 ea (by
      rw [Offset.add_add]; exact in_scr (p'.hw F) (by omega_using [hxn, hw])) fun v₃ w₃ => WP.block_nil ?_
    have fr : Frame [R₀] v₂.mem v₃.mem := by
      rw [w₃.mem]
      refine (frame_store (n := 4) _ rfl).sub fun q hq => ⟨_, List.mem_singleton_self _, ?_⟩
      rw [List.mem_singleton.mp hq]; exact Offset.sub_base _ (by omega_using [hw])
    obtain ⟨p₃, R₃⟩ := p'.far H F (u' := v₃) w₃.gpr w₃.rd w₃.wr (fr.sub fun q hq => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hq]; exact sub⟩)
    refine ⟨rfl, p₃, fun q hq => by rw [w₃.gpr, g' q hq], fun r hr l hl => by rw [R₃ r hr l hl, q₂, R r hr l hl],
      f.trans (by rw [← m']; exact fr), fun w' hw' => ?_⟩
    rw [w₃.mem, m', hx']
    by_cases e : w' = w
    · rw [e]; exact Mem.readW_writeW_self32 _ _ _
    · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [e]) (by omega_using [hw', hw]) (by omega_using [hw])) (by decide)]
      exact W w' (by omega_using [hw', e])
  refine wp_addi fun u₄ w₄ => wp_addi fun u₅ w₅ => wp_cmpi fun u₆ g₆ m₆ rd₆ wr₆ _ z₆ => WP.block_nil ?_
  have g₅ : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .r10 → u₅.gpr g = u.gpr g := fun q a b c => by rw [w₅.other q c, w₄.other q b, g₃ q a]
  have m₅ : u₅.mem = u₃.mem := by rw [w₅.mem, w₄.mem]
  have q₅ : ∀ r l, rw' V u₅ r l = rw' V u₃ r l := fun r l => by rw [vrw w₅ (by decide), vrw w₄ (by decide)]
  have k₅ : Lvs.K V C δ 6 u₅ := p₃.step H F (fun r hr => by
      rw [w₅.other r fun e => by subst e; revert hr; decide, w₄.other r fun e => by subst e; revert hr; decide]) (w₅.rd.trans w₄.rd)
    (w₅.wr.trans w₄.wr) (by rw [m₅]; exact Frame.refl _ _) ((q₅ _ _).trans p₃.w2) (fun _ _ _ => q₅ _ _) fun _ _ => q₅ _ _
  have t₅ : u₅.gpr .r10 = BitVec.ofNat 64 (n + 1) := by
    rw [w₅.gpr, w₄.other _ (by decide), g₃ _ (by decide), h.r10, one64, ← BitVec.ofNat_add]
  have Q : ∀ r < 24, ∀ l < 4 * V.G, rw' V u₅ r l = rw' V u r l := fun r hr l hl => (q₅ r l).trans (R₃ r hr l hl)
  have G₅ : GI V C δ 6 (x + 4 * V.G) (x + 4 * V.G) (x + (n + 1)) u₅ := by
    refine ⟨k₅, fun j hj => (vb_congr fun k hk => Q (16 + k) (by omega_using [hk]) j hj).trans (h.gi.cap j hj), fun i hi => ?_, ?_,
      (g₅ _ (by decide) (by decide) (by decide)).trans h.gi.r11⟩
    · rw [m₅]
      by_cases e : i = x + n
      · rw [e, bytes_of_words (f := fun r => rw' V u r n) (r := 0) W₃, ← Nat.add_assoc]; exact h.vals n hn
      · refine (bytesAt_frame f₃ (fun q hq => ?_) (by decide)).trans (h.gi.nd i (by omega_using [hi, e]))
        rw [List.mem_singleton.mp hq]
        exact Offset.disjoint C.S (by omega_using [e]) (by omega_using [hi, hxn]) (by omega_using [hxn])
    · rw [w₅.other _ (by decide), w₄.gpr, g₃ _ (by decide), h.gi.rsi, show BitVec.signExtend 64 (16 : BitVec 32) = BitVec.ofNat 64 16 from by decide,
        ← BitVec.ofNat_add]
      exact congrArg _ (by omega_using [])
  have q₆ : ∀ r l, rw' V u₆ r l = rw' V u₅ r l := fun r l => by unfold rw'; rw [g₆, m₆]
  refine ⟨⟨G₅.flg g₆ m₆ rd₆ wr₆, by rw [g₆, t₅], fun j hj => (vb_congr fun k hk => (q₆ (0 + k) j).trans (Q (0 + k) (by omega_using [hk]) j hj)).trans (h.vals j hj)⟩, ?_⟩
  rw [z₆, t₅, sext_ofNat (by omega_using [hG]), zf_eq (by omega_using [hn, hG]) (by omega_using [hG])]

/-! ## The groups -/

/-- A group. -/
theorem fgroup_ok (H : Ok V) (F : From C) {x : Nat} (hd : 4 * V.G ∣ x) (hx : x + 4 * V.G ≤ 512) (h : GI V C δ 6 x x x u) :
    WP isa V.fgroup.inline u fun u' => GI V C δ 6 (x + 4 * V.G) (x + 4 * V.G) (x + 4 * V.G) u' ∧
      u'.zf = some (decide (x + 4 * V.G = 512)) := by
  have h0 : 0 < 4 * V.G := by have := rowsLen H; omega_using [this]
  have hx' : x ≤ 512 := by omega_using [hx]
  refine WP.seq <| WP.mono (seeds_ok H F hx' h) fun _ h₁ =>
    WP.seq <| WP.mono (count_wp (fun n hn s hs => fprepLane_ok H F hx' hn hs) h0 h₁) fun _ h₂ =>
    WP.seq <| WP.mono (hash1_ok H F hd hx h₂) fun _ h₃ =>
    WP.seq <| WP.mono (hash2_ok H F hx h₃) fun _ ⟨h₄, t₄⟩ =>
    WP.seq <| WP.mono (count_wp (I := NL V C δ x) (fun n hn s hs => foutLane_ok H F hx hn hs) h0 ⟨h₄.gi, t₄, h₄.vals⟩) fun _ h₅ =>
      wp_cmpi fun _ g₆ m₆ rd₆ wr₆ _ z₆ => WP.block_nil ⟨h₅.gi.flg g₆ m₆ rd₆ wr₆, ?_⟩
  rw [z₆, h₅.gi.rsi, show BitVec.signExtend 64 (8192 : BitVec 32) = BitVec.ofNat 64 8192 from by decide, zf_eq (by omega_using [hx]) (by decide)]
  exact congrArg some (decide_eq_decide.mpr (by omega_using []))

/-- The groups' invariant, after `g` of them. -/
def Gs (V : Vec) (C : Ctx) (δ g : Nat) : State → Prop := GI V C δ 6 (4 * V.G * g) (4 * V.G * g) (4 * V.G * g)

/-- The number of groups. -/
def ng (V : Vec) : Nat := 512 / (4 * V.G)

theorem ng_mul (H : Ok V) : 4 * V.G * ng V = 512 ∧ 0 < ng V := by
  unfold ng; rcases H.hG with h | h <;> rw [h] <;> decide

theorem gs_step (H : Ok V) (F : From C) (g : Nat) (hg : g < ng V) (s : State) (h : Gs V C δ g s) :
    WP isa V.fgroup.inline s fun s' => Gs V C δ (g + 1) s' ∧ s'.zf = some (decide (g + 1 = ng V)) := by
  obtain ⟨e, _⟩ := ng_mul H
  have hG : 0 < 4 * V.G := by have := rowsLen H; omega_using [this]
  have hm := Nat.mul_le_mul_left (4 * V.G) (show g + 1 ≤ ng V from hg)
  rw [e] at hm
  refine WP.mono (fgroup_ok H F (Nat.dvd_mul_right ..) (by rw [← Nat.mul_succ]; exact hm) h) fun s' ⟨h', z⟩ => ⟨h', ?_⟩
  rw [z, ← Nat.mul_succ, ← e]
  exact congrArg some (decide_eq_decide.mpr ⟨fun c => Nat.eq_of_mul_eq_mul_left hG c, fun c => by rw [← c]⟩)

/-! ## Before the groups -/

theorem K.var {S' : Addr} (hS : S' = C.S) {m : Mem} (hf : Frame [⟨C.S, 1600⟩] C.t₀.mem m) {i : Nat} (hi : i < 9) :
    m.readW (at' S' (Layout.oVar 2 i)) 64 = C.t₀.mem.readW (at' C.S (Layout.oVar 2 i)) 64 := by
  subst hS
  refine hf.readW (r := ⟨at' C.S (Layout.oVar 2 i), 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
  rw [List.mem_singleton.mp hr, Fors.oVar2]
  exact Offset.disjoint_base C.S (by omega_using []) (by omega_using [hi])

theorem ea_var {s : State} {i : Nat} (h : s.gpr .rbx = C.S) : s.ea (Impl.SlhDsa.X86_64.Fors.var i) = at' C.S (Layout.oVar 2 i) := by
  rw [← h]; exact at_off ..

theorem w2_eq (a16 : List Byte) {kp : Nat} (hk : kp < 2 ^ 32) :
    ((tree8 a16 <<< 24 ||| BitVec.ofNat 64 kp >>> 16) ||| (0x60000 : BitVec 32).signExtend 64).setWidth 32 = tyw a16 kp 6 := by
  have hs : (0x60000 : BitVec 32).signExtend 64 = (0x60000 : BitVec 64) := by decide
  have h : ∀ i, (BitVec.ofNat 64 kp).getLsbD i = (BitVec.ofNat 32 kp).getLsbD i := fun i => by
    rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    by_cases c : i < 32
    · simp [c, show i < 64 by omega_using [c]]
    · simp [c, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt c)))]
  rw [hs]
  unfold tyw tree8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', h]
  iterate 32 (rcases i with _ | i; · simp)
  omega

/-- The shared words. -/
theorem fshared_ok (H : Ok V) (F : From C) (p : VB C.S C.t₀ u ∧ Rdy V δ u) (hdi : u.gpr .rdi = C.AU) (hax : u.gpr .rax = tree8 C.a16) :
    WP isa (.block V.fshared) u fun v => (VB C.S C.t₀ v ∧ Rdy V δ v) ∧ v.gpr .rdi = C.AU ∧
      (∀ k < 8, rw' V v 23 k = if k = uHash then 0 else if k = uOnes then 0xffffffff else if k = uLen then 816 else
        if k = uPad then 0x8000 else if k = uStep then BitVec.ofNat 32 (C.V4 + C.idx) else if k = uW2 then tyw C.a16 C.kp 6 else rw' V u 23 k) ∧
      rw' V v 20 0 = BitVec.ofNat 32 C.kp <<< 16 := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have hw : ∀ k < 8, k < 4 * V.G := fun k hk => Nat.lt_of_lt_of_le hk hG
  have bx := F.bx
  unfold Vec.fshared
  refine wp_shl (by decide) (by decide) fun u₁ w₁ => wp_mov fun u₂ w₂ => wp_shr (by decide) (by decide) fun u₃ w₃ => wp_or fun u₄ w₄ =>
    wp_ori fun u₅ w₅ => ?_
  have p₅ := VB.up H bx (VB.up H bx (VB.up H bx (VB.up H bx (VB.up H bx p w₁ (by decide)) w₂ (by decide)) w₃ (by decide)) w₄ (by decide)) w₅ (by decide)
  have x₅ : (u₅.gpr .rax).setWidth 32 = tyw C.a16 C.kp 6 := by
    rw [w₅.gpr, w₄.gpr, w₃.gpr, w₃.other _ (by decide), w₂.gpr, w₂.other _ (by decide), w₁.gpr, w₁.other _ (by decide), hax,
      p.1.gpr _ (by decide), F.r12]
    exact w2_eq _ F.hk
  refine wp_rowSet H p₅.2 (r := 23) (j := uW2) (by decide) (hw _ (by decide)) fun u₆ e₆ => ?_
  have p₆ := VB.sm H bx p₅ e₆
  refine wp_mov fun u₇ w₇ => ?_
  have p₇ := VB.up H bx p₆ w₇ (by decide)
  refine wp_addm (ea_var ((p₇.1.gpr _ (by decide)).trans bx)) (by
    rw [p₇.1.wr, Fors.oVar2]; exact in_scr' F.hw (by decide)) fun u₈ w₈ => ?_
  have p₈ := VB.up H bx p₇ w₈ (by decide)
  have x₈ : (u₈.gpr .rax).setWidth 32 = BitVec.ofNat 32 (C.V4 + C.idx) := by
    rw [w₈.gpr, K.var (C := C) rfl p₇.1.frame (by decide), F.v4, w₇.gpr, p₆.1.gpr _ (by decide), F.r13, ← BitVec.ofNat_add,
      BitVec.setWidth_ofNat_of_le (by decide), Nat.add_comm]
  refine wp_rowSet H p₈.2 (r := 23) (j := uStep) (by decide) (hw _ (by decide)) fun u₉ e₉ => wp_mov32i fun u₁₀ w₁₀ => ?_
  have p₁₀ := VB.up H bx (VB.sm H bx p₈ e₉) w₁₀ (by decide)
  refine wp_rowSet H p₁₀.2 (r := 23) (j := uPad) (by decide) (hw _ (by decide)) fun u₁₁ e₁₁ => wp_mov32i fun u₁₂ w₁₂ => ?_
  have p₁₂ := VB.up H bx (VB.sm H bx p₁₀ e₁₁) w₁₂ (by decide)
  refine wp_rowSet H p₁₂.2 (r := 23) (j := uLen) (by decide) (hw _ (by decide)) fun u₁₃ e₁₃ => wp_mov32i fun u₁₄ w₁₄ => ?_
  have p₁₄ := VB.up H bx (VB.sm H bx p₁₂ e₁₃) w₁₄ (by decide)
  refine wp_rowSet H p₁₄.2 (r := 23) (j := uOnes) (by decide) (hw _ (by decide)) fun u₁₅ e₁₅ => wp_mov32i fun u₁₆ w₁₆ => ?_
  have p₁₆ := VB.up H bx (VB.sm H bx p₁₄ e₁₅) w₁₆ (by decide)
  refine wp_rowSet H p₁₆.2 (r := 23) (j := uHash) (by decide) (hw _ (by decide)) fun u₁₇ e₁₇ => wp_mov fun u₁₈ w₁₈ =>
    wp_shl (by decide) (by decide) fun u₁₉ w₁₉ => ?_
  have p₁₇ := VB.sm H bx p₁₆ e₁₇
  have p₁₉ := VB.up H bx (VB.up H bx p₁₇ w₁₈ (by decide)) w₁₉ (by decide)
  have x₁₉ : (u₁₉.gpr .rax).setWidth 32 = BitVec.ofNat 32 C.kp <<< 16 := by
    rw [w₁₉.gpr, w₁₈.gpr, p₁₇.1.gpr _ (by decide), F.r12]; exact shl16_trunc _
  refine wp_rowSet H p₁₉.2 (r := 20) (j := 0) (by decide) (hw _ (by decide)) fun u₂₀ e₂₀ => WP.block_nil
    ⟨VB.sm H bx p₁₉ e₂₀, ?_, fun k hk => ?_, ?_⟩
  · rw [e₂₀.gpr, w₁₉.other _ (by decide), w₁₈.other _ (by decide), e₁₇.gpr, w₁₆.other _ (by decide), e₁₅.gpr, w₁₄.other _ (by decide),
      e₁₃.gpr, w₁₂.other _ (by decide), e₁₁.gpr, w₁₀.other _ (by decide), e₉.gpr, w₈.other _ (by decide), w₇.other _ (by decide), e₆.gpr,
      w₅.other _ (by decide), w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide), hdi]
  · have l := hw k hk
    have n : 23 < 24 := by decide
    rw [e₂₀.rw' n l, ite_eq_right (by omega_using []), vrw w₁₉ (by decide), vrw w₁₈ (by decide), e₁₇.rw' n l, vrw w₁₆ (by decide),
      e₁₅.rw' n l, vrw w₁₄ (by decide), e₁₃.rw' n l, vrw w₁₂ (by decide), e₁₁.rw' n l, vrw w₁₀ (by decide), e₉.rw' n l,
      vrw w₈ (by decide), vrw w₇ (by decide), e₆.rw' n l, vrw w₅ (by decide), vrw w₄ (by decide), vrw w₃ (by decide), vrw w₂ (by decide),
      vrw w₁ (by decide), x₅, x₈, w₁₀.gpr, w₁₂.gpr, w₁₄.gpr, w₁₆.gpr]
    simp only [true_and, trunc_id]
  · rw [e₂₀.rw' (by decide) (hw _ (by decide)), ite_eq_left ⟨rfl, rfl⟩, x₁₉]

/-- The rows. -/
theorem frows_ok (H : Ok V) (F : From C) (p : VB C.S C.t₀ u ∧ Rdy V δ u) (h20 : rw' V u 20 0 = BitVec.ofNat 32 C.kp <<< 16) :
    WP isa (.block V.frows) u fun v => (VB C.S C.t₀ v ∧ Rdy V δ v) ∧ v.gpr = u.gpr ∧ (∀ k < 8, rw' V v 23 k = rw' V u 23 k) ∧
      (∀ j < 4 * V.G, rw' V v 20 j = BitVec.ofNat 32 C.kp <<< 16) ∧ ∀ k < 4, ∀ j < 4 * V.G, rw' V v (16 + k) j = 0 := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have hw : ∀ k < 8, k < 4 * V.G := fun k hk => Nat.lt_of_lt_of_le hk hG
  have sm : ∀ {v v' : State}, VB C.S C.t₀ v ∧ Rdy V δ v → Same V v v' → VB C.S C.t₀ v' ∧ Rdy V δ v' := fun p e =>
    p.1.step H F.bx p.2 (fun _ _ => by rw [e.gpr]) e.rd e.wr e.frame
  have rs : ∀ {v v' : State}, Rest v v' → Same V v v' := fun e => ⟨e.gpr, e.rd, e.wr, e.syms, by rw [e.mem]; exact Frame.refl _ _⟩
  have rr : ∀ {v v' : State}, Rest v v' → ∀ r l, rw' V v' r l = rw' V v r l := fun e r l => by unfold rw'; rw [e.gpr, e.mem]
  unfold Vec.frows
  refine WP.block_append (M := isa) (l₁ := [V.bcst .xmm8 (V.row 20), V.store (V.row 20) .xmm8, V.xor .xmm8 .xmm8 .xmm8]) ?_
  refine WP.block_append (M := isa) (l₁ := [V.bcst .xmm8 (V.row 20)]) (l₂ := [V.store (V.row 20) .xmm8, V.xor .xmm8 .xmm8 .xmm8])
    (WP.mono (H.bcst (row_ea V u 20) (inRegions_rw (p.2.row H (k := 4) (at_lt H (r := 20) (j := 0) (by decide) (hw _ (by decide))))))
      fun u₁ v₁ => ?_)
  have p₁ := sm p (rs v₁.toRest)
  refine WP.block_append (M := isa) (l₁ := [V.store (V.row 20) .xmm8]) (l₂ := [V.xor .xmm8 .xmm8 .xmm8]) (WP.mono (wp_rowStore H p₁.2 (r := 20) (by decide) (x := .xmm8) (by decide)) fun u₂ ⟨e₂, r₂⟩ => ?_)
  have p₂ := sm p₁ e₂
  refine WP.mono H.xor fun u₃ v₃ => ?_
  have p₃ := sm p₂ (rs v₃.toRest)
  have z₃ : ∀ j < 4 * V.G, u₃.zdword .xmm8 j = 0 := fun j hj => (v₃.val j hj).trans BitVec.xor_self
  have a₂ : ∀ j < 4 * V.G, rw' V u₃ 20 j = BitVec.ofNat 32 C.kp <<< 16 := fun j hj => by
    rw [rr v₃.toRest, r₂ 20 (by decide) j hj (by omega_using []), ite_eq_left rfl, v₁.val j hj]; exact h20
  have s₃ : ∀ k < 8, rw' V u₃ 23 k = rw' V u 23 k := fun k hk => by
    rw [rr v₃.toRest, r₂ 23 (by decide) k (hw k hk) (fun _ => hk), ite_eq_right (by omega_using []), rr v₁.toRest]
  have L : ∀ K ≤ 4, WP isa (.block ((List.range K).map fun k => V.store (V.row (16 + k)) .xmm8)) u₃ fun v => (VB C.S C.t₀ v ∧ Rdy V δ v) ∧
      v.gpr = u₃.gpr ∧ (∀ j < 4 * V.G, v.zdword .xmm8 j = 0) ∧ (∀ k < 8, rw' V v 23 k = rw' V u₃ 23 k) ∧
      (∀ j < 4 * V.G, rw' V v 20 j = rw' V u₃ 20 j) ∧ ∀ k < K, ∀ j < 4 * V.G, rw' V v (16 + k) j = 0 := by
    intro K
    induction K with
    | zero => exact fun _ => WP.block_nil ⟨p₃, rfl, z₃, fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ K ih =>
      intro hK
      rw [List.range_succ, List.map_append]
      refine WP.block_append (WP.mono (ih (Nat.le_of_succ_le hK)) fun v ⟨pv, gv, zv, sv, tv, cv⟩ => ?_)
      refine WP.mono (St.store H (st_of pv.2) (r := 16 + K) (by omega_using [hK]) (x := .xmm8) (by decide) (row_ea V v _)) fun v' ⟨e, t⟩ => ?_
      have m : ∀ r < 23, ∀ j < 4 * V.G, rw' V v' r j = if r = 16 + K then v.zdword .xmm8 j else rw' V v r j := t.m
      refine ⟨sm pv e, e.gpr.trans gv, fun j hj => (t.x .xmm8 (by decide) j hj).trans (zv j hj), fun k hk => (t.sh k (by omega_using [hk])).trans (sv k hk),
        fun j hj => ?_, fun k hk j hj => ?_⟩
      · rw [m 20 (by decide) j hj, ite_eq_right (by omega_using [hK])]; exact tv j hj
      · rw [m _ (by omega_using [hk, hK]) j hj]
        by_cases c : k = K
        · rw [ite_eq_left (by rw [c])]; exact zv j hj
        · rw [ite_eq_right (by omega_using [c])]; exact cv k (by omega_using [hk, c]) j hj
  refine WP.mono (L 4 (Nat.le_refl _)) fun v ⟨pv, gv, _, sv, tv, cv⟩ => ⟨pv, ?_, fun k hk => (sv k hk).trans (s₃ k hk), fun j hj => (tv j hj).trans (a₂ j hj), cv⟩
  rw [gv, v₃.gpr, e₂.gpr, v₁.gpr]

theorem vb_zero {m : Nat → Word} {r : Nat} (h : ∀ k < 4, m (r + k) = 0) : vb m r = List.replicate 16 0 := by
  have e : vb m r = vb (fun _ => 0) 0 := vb_congr h
  rw [e]; decide

theorem fpro_ok (H : Ok V) (F : From C) : WP isa (.block V.fpro) C.t₀ (Gs V C (dl C.S) 0) := by
  have bx := F.bx
  unfold Vec.fpro
  refine wp_movm (ea_var bx) (by rw [Fors.oVar2]; exact in_scr' F.hw (by decide)) fun u₁ w₁ => ?_
  -- The rest runs from a state whose memory is the entry state's.
  have b₁ : u₁.gpr .rbx = C.S := (w₁.other _ (by decide)).trans bx
  rw [show ∀ l : List Instr, [].append l = l from fun _ => rfl, WP.block_append_iff]
  refine WP.mono (head_ok (a16 := C.a16) (pkSeed := C.pk) H b₁ (by rw [w₁.wr]; exact F.hw) F.hS (by rw [w₁.mem]; exact F.env)) fun u₂ ⟨p₂, g₂, a₂, h0, h1⟩ => ?_
  have p₂' : VB C.S C.t₀ u₂ ∧ Rdy V (dl C.S) u₂ := ⟨⟨fun r hr => (p₂.1.gpr r hr).trans (w₁.other r fun e => by subst e; revert hr; decide),
    p₂.1.rd.trans w₁.rd, p₂.1.wr.trans w₁.wr, by have := p₂.1.frame; rwa [w₁.mem] at this⟩, p₂.2⟩
  have d₂ : u₂.gpr .rdi = C.AU := by rw [g₂ _ (by decide), w₁.gpr, F.v1]
  rw [WP.block_append_iff]
  refine WP.mono (fshared_ok H F p₂' d₂ a₂) fun u₃ ⟨p₃, d₃, s₃, t₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (frows_ok H F p₃ t₃) fun u₄ ⟨p₄, g₄, s₄, t₄, c₄⟩ => ?_
  have b₄ : u₄.gpr .rbx = C.S := (p₄.1.gpr _ (by decide)).trans bx
  have iv : ∀ {i : Nat}, i < 9 → ∀ {v : State}, v.wr = C.t₀.wr → InRegions (v.rd ++ v.wr) (at' C.S (Layout.oVar 2 i)) 8 := fun hi v e => by
    rw [e, Fors.oVar2]; exact in_scr' F.hw (by omega_using [hi])
  refine wp_movm (ea_var b₄) (iv (by decide) p₄.1.wr) fun u₅ w₅ => ?_
  have p₅ := VB.up H bx p₄ w₅ (by decide)
  refine wp_addm (ea_var ((p₅.1.gpr _ (by decide)).trans bx)) (iv (by decide) p₅.1.wr) fun u₆ w₆ => wp_mov32i fun u₇ w₇ => WP.block_nil ?_
  have p₇ := VB.up H bx (VB.up H bx p₅ w₆ (by decide)) w₇ (by decide)
  have R : ∀ r l, rw' V u₇ r l = rw' V u₄ r l := fun r l => by rw [vrw w₇ (by decide), vrw w₆ (by decide), vrw w₅ (by decide)]
  have S' : ∀ k < 8, rw' V u₇ 23 k = _ := fun k hk => (R 23 k).trans ((s₄ k hk).trans (s₃ k hk))
  show GI V C (dl C.S) 6 (4 * V.G * 0) (4 * V.G * 0) (4 * V.G * 0) u₇
  rw [Nat.mul_zero]
  refine ⟨⟨p₇.1.gpr, p₇.1.rd, p₇.1.wr, p₇.1.frame.mono fun r hr => ?_, p₇.2, ?_, (S' _ (by decide)).trans h0, (S' _ (by decide)).trans h1,
    S' _ (by decide), S' _ (by decide), S' _ (by decide), S' _ (by decide), S' _ (by decide), S' _ (by decide), fun j hj => (R _ _).trans (t₄ j hj)⟩,
    fun j hj => ?_, fun _ h => absurd h (Nat.not_lt_zero _), w₇.gpr, ?_⟩
  · simp only [Ver.OF, List.mem_singleton] at hr; subst hr; exact .head _
  · rw [w₇.other _ (by decide), w₆.other _ (by decide), w₅.other _ (by decide), g₄, d₃]
  · rw [vb_zero fun k hk => (R (16 + k) j).trans (c₄ k hk j hj)]
    exact (ite_eq_right (by omega_using [])).symm
  · rw [w₇.other _ (by decide), w₆.gpr, w₅.gpr, K.var (C := C) rfl p₅.1.frame (by decide), K.var (C := C) rfl p₄.1.frame (by decide), F.v2, F.v4,
      ← BitVec.ofNat_add]; rfl

/-- The groups, from the start. -/
theorem fgroups_ok (H : Ok V) (F : From C) {v : State} (h : Gs V C δ 0 v) : WP isa (.loop V.fgroup.inline .ne) v (Gs V C δ (ng V)) :=
  count_wp (gs_step H F) (ng_mul H).2 h

end VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs
