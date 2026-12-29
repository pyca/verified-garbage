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
open VG.Impl.SlhDsa.X86_64 (Layout restoreRegs)
open VG.Impl.SlhDsa.X86_64.WotsShake
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.SlhDsa.X86_64.Wots4
open VG.Proof.SlhDsa.X86_64.WotsSha2 (frame_store wp_ctl readW_ext)

variable {p : Params} {stk : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}
variable {hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed}

/-! ## A lane's value to its message in `B` -/

/-- `toB` of lane `k`, after `W` words of `v`. -/
structure TB (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) (k i : Nat) (v : List Byte) (u₀ : State) (W : Nat) (u : State) : Prop where
  base : Base hE u
  gpr : ∀ g, g ≠ .rax → u.gpr g = u₀.gpr g
  words : ∀ w < W, ∀ d < 8, u.mem (at' S (Layout.laneB k + p.n + 32 + i * p.n + 8 * w + d)) = v.getD (8 * w + d) 0
  frame : Frame [bR p S k i] u₀.mem u.mem

theorem toB_ok (H : Ok p stk) {c : Nat} (hc : p.n = 8 * c) (hcw : nw (L p) = c) {k i r b : Nat} (hk : k < 4) (hi : i < p.len)
    {v : List Byte} (hv : v.length = p.n) {u : State} (hb : Base hE u) (h8 : u.gpr .r8 = at' S b)
    (h14 : u.gpr .r14 = at' S (i * p.n + 2208 * k)) (hin : ∀ w < c, b + 32 * (r + w) + 8 ≤ 1600)
    (hs : ∀ w < c, ∀ d < 8, u.mem (at' S (b + 32 * (r + w) + d)) = v.getD (8 * w + d) 0) :
    WP isa (.block (toB (L p) r)) u fun u' => PutB hE k i v u u' ∧ u'.gpr .r8 = u.gpr .r8 := by
  have hz := H.sz
  have hn := hz.n32
  have hfit := bm_fit hz hk hi
  rw [laneB_eq, strideB_eq] at hfit
  have hB : Layout.laneB k = 3808 + 2208 * k := laneB_eq k
  unfold toB
  rw [hcw]
  refine WP.mono (wp_range_flatMap (P := TB hE k i v u) c
    ⟨hb, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩ fun w hw t h => ?_)
    fun t h => ⟨⟨h.base, fun g h₁ _ => h.gpr g h₁, ?_, h.frame⟩, h.gpr _ (by decide)⟩
  · have hi' := hin w hw
    have ea : t.ea (at_ .r8 (32 * (r + w))) = at' S (b + 32 * (r + w)) := by
      rw [WotsSha2.at_off, h.gpr _ (by decide), h8, Offset.add_add]
    have hA : Layout.laneB k + p.n + 32 + i * p.n + 8 * w + 8 ≤ 65536 := by rw [hB]; omega_using [hk, hw, hc, hfit]
    refine wp_movm ea (hE.inScr' h.base.rd h.base.wr (by omega_using [hi'])) fun t₁ w₁ => ?_
    have b₁ := h.base.regs w₁.mem w₁.rd w₁.wr fun g hg => w₁.other g (base_regs_ne hg)
    refine wp_store (a := at' S (Layout.laneB k + p.n + 32 + i * p.n + 8 * w)) (by
      rw [WotsSha2.at_off, w₁.other _ (by decide), h.gpr _ (by decide), h14, Offset.add_add, show (L p).msgOff = p.n + 32 from rfl,
        ← Nat.add_assoc, offP]) (hE.inScr b₁.wr hA) fun t₂ w₂ => WP.block_nil ?_
    -- The value read, which the writes before have left.
    have val : ∀ d < 8, (t₁.gpr .rax).extractLsb' (8 * d) 8 = v.getD (8 * w + d) 0 := fun d hd => by
      rw [w₁.gpr, readW_ext _ _ hd, Offset.add_add, ← hs w hw d hd]
      exact byte_keep h.frame (Or.inl (by rw [hB]; omega_using [hi', hd])) (by rw [hB]; omega_using [hfit, hk]) (by omega_using [hi', hd])
    have hsub : Region.Sub ⟨at' S (Layout.laneB k + p.n + 32 + i * p.n + 8 * w), 8⟩ (bR p S k i) := by
      rw [show at' S (Layout.laneB k + p.n + 32 + i * p.n + 8 * w) = at' S (Layout.laneB k + p.n + 32 + i * p.n) + BitVec.ofNat 64 (8 * w) from
        (Offset.add_add ..).symm]
      exact Offset.sub_base _ (by omega_using [hw, hc])
    have fr : Frame [⟨at' S (Layout.laneB k + p.n + 32 + i * p.n + 8 * w), 8⟩] t.mem t₂.mem := by
      rw [w₂.mem, w₁.mem]; exact frame_store (n := 8) _ rfl
    refine ⟨b₁.ofFrame w₂.rd w₂.wr (fun g _ => by rw [w₂.gpr]) (by rw [w₁.mem]; exact fr) (fun q hq => ?_) (fun q hq => ?_),
      fun g hg => by rw [w₂.gpr, w₁.other g hg, h.gpr g hg], fun w' hw' d hd => ?_, h.frame.trans (fr.sub fun q hq => ?_)⟩
    · rw [List.mem_singleton.mp hq]
      obtain ⟨R, hR, hs⟩ := bR_wch hz hk hi S sig kp (σ.gpr .rsp) stk
      exact ⟨R, hR, fun x hx => hs x (hsub x hx)⟩
    · rw [List.mem_singleton.mp hq]
      exact Entry.dscr (Or.inl (by rw [hB]; omega_using [])) (by decide) hA
    · by_cases e : w' = w
      · subst e
        rw [w₂.mem, show at' S (Layout.laneB k + p.n + 32 + i * p.n + 8 * w' + d) =
          at' S (Layout.laneB k + p.n + 32 + i * p.n + 8 * w') + BitVec.ofNat 64 d from (Offset.add_add ..).symm, writeW_byte _ _ _ (by omega_using [hd]) (by decide)]
        exact val d hd
      · rw [byte_keep fr (by omega_using [e, hd]) hA (by rw [hB]; omega_using [hw', hw, hc, hd, hfit, hk])]
        exact h.words w' (by omega_using [e, hw']) d hd
    · rw [List.mem_singleton.mp hq]
      exact ⟨_, List.mem_singleton_self _, hsub⟩
  · apply List.ext_getElem (by rw [bytesAt_length', hv])
    intro q h₁ h₂
    have hq : q < 8 * c := by rw [bytesAt_length'] at h₁; omega_using [h₁, hc]
    have := h.words (q / 8) (by omega_using [hq]) (q % 8) (by omega_using [])
    rw [Nat.add_assoc, Nat.div_add_mod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some] at this
    rw [← this]
    simp only [bytesAt, List.getElem_map, List.getElem_range]
    exact congrArg _ (Offset.add_add ..)

/-! ## One chain -/

/-- After `g` chains of a group, from the memory `m₁` after `bound`. -/
structure OInv (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) (i e : Nat) (m₁ : Mem) (g : Nat) (u : State) : Prop where
  inv : ChainInv hE (i + g) u
  r8 : u.gpr .r8 = at' S (800 * g)
  r10 : u.gpr .r10 = BitVec.ofNat 64 e
  rows : ∀ o < 1600, u.mem (at' S o) = m₁ (at' S o)

theorem out_ok (H : Ok p stk) {c : Nat} (hcn : p.n = 8 * c) (hcw : nw (L p) = c) (c4 : c ≤ 4) {i e g : Nat} {m₁ : Mem}
    (R : Rows p σ S kp pkSeed a16 skSeed c i m₁) (hg : g < 2)
    (he : i + g < e) (hel : e ≤ p.len) {t : State} (h : OInv hE i e m₁ g t) :
    WP isa (out (L p)) t fun u => (ctl u.mxcsr = ctl t.mxcsr → OInv hE i e m₁ (g + 1) u) ∧
      u.zf = some (decide (i + g + 1 = e)) := by
  have hz := H.sz
  have hn := hz.n32
  have hll := hz.len
  have hc : i + g < p.len := by omega_using [he, hel]
  have hfit : ∀ r < 12, ∀ k < 4, 800 * g + 8 * k + 32 * r + 8 ≤ 1600 := fun r hr k hk => by omega_using [hr, hk, hg]
  have hrow : ∀ r k d, 800 * g + 8 * k + 32 * r + d = oRow g r + 8 * k + d := fun r k d => by unfold oRow; omega_using []
  refine WP.seq (WP.mono (outLanes_ok hE hz (c := i + g) (b := 800 * g) (dr := 8) hc h.inv.base h.inv.r13 h.r8 (fun k hk u hb h8 h14 hl => ?_)
    fun k hk u hb h8 h14 hl => ?_) fun u o => ?_)
  · refine WP.mono (toB_ok H hcn hcw (v := cv p skSeed pkSeed a16 kp k (i + g) (digitAt σ.mem S (i + g))) (r := 8) hk hc (cv_length H hE hk) hb h8 h14 (fun w hw => hfit _ (by omega_using [hw, c4]) k hk)
      fun w hw d hd => ?_) fun u' ⟨p, r8⟩ => ⟨p, ?_⟩
    · have := hfit (8 + w) (by omega_using [hw, c4]) k hk
      rw [hl _ (by omega_using [this, hd]), h.rows _ (by omega_using [this, hd]), hrow]
      exact R.caps g hg hc w hw k hk d hd
    · exact r8.trans h8
  · refine WP.block_append (WP.mono (toB_ok H hcn hcw (v := cv p skSeed pkSeed a16 kp k (i + g) 15) (r := 0) hk hc (cv_length H hE hk) hb h8 h14
      (fun w hw => hfit _ (by omega_using [hw, c4]) k hk) fun w hw d hd => ?_) fun u' ⟨p, r8⟩ => wp_addi fun u₂ w₂ => WP.block_nil ⟨?_, ?_⟩)
    · have := hfit (0 + w) (by omega_using [hw, c4]) k hk
      rw [hl _ (by omega_using [this, hd]), h.rows _ (by omega_using [this, hd]), hrow, Nat.zero_add]
      exact R.vals g hg w hw k hk d hd
    · exact ⟨p.base.upd w₂ (by decide), fun g h₁ h₂ => by rw [w₂.other g h₂, p.gpr g h₁ h₂], by rw [w₂.mem]; exact p.val,
        by rw [w₂.mem]; exact p.frame⟩
    · rw [w₂.gpr, r8, h8]; exact next_at S (by decide) _ k
  · refine wp_addi fun u₁ w₁ => wp_addi fun u₂ w₂ => wp_cmp fun u₃ g₃ m₃ rd₃ wr₃ _ _ zf₃ => WP.block_nil ?_
    have hm : u₃.mem = u.mem := by rw [m₃, w₂.mem, w₁.mem]
    have r13₂ : u₂.gpr .r13 = BitVec.ofNat 64 (i + (g + 1)) := by
      rw [w₂.gpr, w₁.other _ (by decide), o.r13, h.inv.r13, sx1, ← BitVec.ofNat_add]; rfl
    have r10₂ : u₂.gpr .r10 = BitVec.ofNat 64 e := by rw [w₂.other _ (by decide), w₁.other _ (by decide), o.r10, h.r10]
    refine ⟨fun hmx => ⟨h.inv.out hz hc o (((o.base.upd w₁ (by decide)).upd w₂ (by decide)).regs m₃ rd₃ wr₃ fun g _ => by rw [g₃]) hm hmx
      (by rw [g₃]; exact r13₂), ?_, by rw [g₃, r10₂], fun x hx => ?_⟩, ?_⟩
    · rw [g₃, w₂.other _ (by decide), w₁.gpr, o.r8, show BitVec.signExtend 64 (768 : BitVec 32) = BitVec.ofNat 64 768 from by decide,
        Offset.add_add]; rfl
    · rw [hm, OR_low hE hz hc o.fr x hx, h.rows x hx]
    · rw [zf₃, r13₂, r10₂, zf_eq (by omega_using [hc, hll, hn]) (by omega_using [hel, hll, hn])]; rfl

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
  out : ctlOk (out Λ) = true

/-- The chains of a group, one after the other. -/
theorem outs_ok (H : Ok p stk) (hmx : ctlOk (out (L p)) = true) {c : Nat} (hcn : p.n = 8 * c) (hcw : nw (L p) = c) (c4 : c ≤ 4)
    {i e : Nat} {m₁ : Mem} (R : Rows p σ S kp pkSeed a16 skSeed c i m₁) (he : i < e) (he2 : e ≤ i + 2) (hel : e ≤ p.len) {t : State}
    (h : OInv hE i e m₁ 0 t) : WP isa (.loop (out (L p)) .ne) t (OInv hE i e m₁ (e - i)) := by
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
