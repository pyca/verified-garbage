module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Prep
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Out
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the results of a group and its loops, apart from the steps' and the lanes' proofs.

/-!
# SLH-DSA (SHA2) on x86-64: a group of a signature's chains

`Vec.voutLane` puts the end of a lane's chain at its place (`outLane_ok`);
`group_ok` puts a group together: it adds the ends of its places of the table
to those of the places before it.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2.Ver

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (WOTS_HASH sha2_128s)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Spec.Sha256 (Word)
open VG.Proof.SlhDsa.X86_64.Wots4 (zf_eq sext_ofNat eval_ne wp_range_flatMap)
open VG.Proof.SlhDsa.X86_64.Levels (in_scr in_scr')

variable {V : Vec} {S sig : Addr} {idx : Nat} {dg : Nat → Byte} {π : Nat → Nat} {pkSeed a16 : List Byte} {t₀ : State}

/-! ## Counting loops -/

/-- A loop that counts to `N`, from an invariant at `n < N`. -/
theorem count_wp {body : Prog isa} {I : Nat → State → Prop} {N : Nat}
    (h : ∀ n < N, ∀ s, I n s → WP isa body s fun s' => I (n + 1) s' ∧ s'.zf = some (decide (n + 1 = N))) {n : Nat} (hn : n < N) {s : State}
    (hs : I n s) : WP isa (.loop body .ne) s (I N) := by
  refine WP.loop (M := isa) (Inv := fun (m : Nat) (u : State) => 1 ≤ m ∧ m ≤ N ∧ I (N - m) u) (fun m u hu => ?_) (N - n) s
    ⟨by omega_using [hn], Nat.sub_le _ _, by rw [show N - (N - n) = n by omega_using [hn]]; exact hs⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  refine WP.mono (h _ (by omega_using [h₁, h₂]) u hu) fun u' ⟨hu', z⟩ => ?_
  by_cases c : m = 1
  · subst c
    rw [show N - 1 + 1 = N by omega_using [h₂]] at hu' z
    exact Or.inl ⟨by rw [eval_ne z, decide_eq_true rfl]; rfl, hu'⟩
  · refine Or.inr ⟨by rw [eval_ne z, decide_eq_false (by omega_using [c, h₁, h₂])]; rfl, m - 1, by omega_using [h₁],
      ⟨by omega_using [c, h₁], by omega_using [h₂], ?_⟩⟩
    rw [show N - (m - 1) = N - m + 1 by omega_using [c, h₁, h₂]]; exact hu'

/-- Such a loop in two runs. -/
theorem count_rel {body : Prog isa} {I₁ I₂ : Nat → State → Prop} {N : Nat}
    (hct : ∀ n < N, RelCT isa (fun a b => I₁ n a ∧ I₂ n b) body fun _ _ => True)
    (h₁ : ∀ n < N, ∀ s, I₁ n s → WP isa body s fun s' => I₁ (n + 1) s' ∧ s'.zf = some (decide (n + 1 = N)))
    (h₂ : ∀ n < N, ∀ s, I₂ n s → WP isa body s fun s' => I₂ (n + 1) s' ∧ s'.zf = some (decide (n + 1 = N))) {n : Nat} (hn : n < N) :
    RelCT isa (fun a b => I₁ n a ∧ I₂ n b) (.loop body .ne) fun _ _ => True := by
  refine RelCT.mono (RelCT.loop (fun m a b => 1 ≤ m ∧ m ≤ N ∧ I₁ (N - m) a ∧ I₂ (N - m) b) (fun m => ?_) (N - n))
    (fun _ _ h => ⟨by omega_using [hn], Nat.sub_le _ _, by rw [show N - (N - n) = n by omega_using [hn]]; exact h⟩) fun _ _ h => h
  by_cases hm : 1 ≤ m ∧ m ≤ N
  swap
  · exact RelCT.of_false fun _ _ h => hm ⟨h.1, h.2.1⟩
  have hl : N - m < N := by omega_using [hm]
  refine RelCT.mono (RelCT.wp (hct _ hl) fun a b h => ⟨h₁ _ hl a h.1, h₂ _ hl b h.2⟩) (fun _ _ h => h.2.2)
    fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ⟨by rw [eval_ne za, eval_ne zb], fun _ => trivial, fun ht => ?_⟩
  rw [eval_ne za] at ht
  have c : ¬ N - m + 1 = N := fun c => by rw [decide_eq_true c] at ht; cases ht
  refine ⟨m - 1, by omega_using [hm], by omega_using [hm, c], by omega_using [hm], ?_⟩
  rw [show N - (m - 1) = N - m + 1 by omega_using [hm, c]]; exact ⟨ha, hb⟩

/-! ## The ends of the chains -/

/-- Where the end of chain `c` goes. -/
abbrev eR (S : Addr) (c : Nat) : Region := ⟨at' S (3856 + c * 16), 16⟩

/-- The end of chain `c`. -/
def fin (pkSeed a16 : List Byte) (idx : Nat) (dg : Nat → Byte) (t₀ : State) (sig : Addr) (c : Nat) : List Byte :=
  val pkSeed a16 idx c (dg c).toNat (sgv t₀ sig c) 15

/-- The ends of the chains at the places below `n` are there. -/
def Ends (S sig : Addr) (idx : Nat) (dg : Nat → Byte) (π : Nat → Nat) (pkSeed a16 : List Byte) (t₀ : State) (n : Nat) (m : Mem) : Prop :=
  ∀ i < n, i < 35 → bytesAt m (at' S (3856 + π i * 16)) 16 = fin pkSeed a16 idx dg t₀ sig (π i)

theorem eR_disj {c c' : Nat} (h : c < 35) (h' : c' < 35) (hc : c ≠ c') : Region.Disjoint (eR S c) (eR S c') :=
  Offset.disjoint S (by omega_using [hc]) (by omega_using [h]) (by omega_using [h'])

/-- What the groups change: the rows, and the ends of the chains. -/
def BF (S : Addr) : List Region := [⟨S, 1600⟩, ⟨at' S 3856, 560⟩]

/-- What a state between groups has of `t₀`, before the first. -/
structure Big (S : Addr) (t₀ u : State) : Prop where
  gpr : ∀ r ∈ calleeSaved, u.gpr r = t₀.gpr r
  rd : u.rd = t₀.rd
  wr : u.wr = t₀.wr
  frame : Frame (BF S) t₀.mem u.mem

theorem VB.big {u : State} (h : VB S t₀ u) : Big S t₀ u :=
  ⟨h.gpr, h.rd, h.wr, h.frame.mono fun r hr => by
    simp only [OF, List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..⟩

theorem Big.trans {u v : State} (h : Big S t₀ u) (h' : Big S u v) : Big S t₀ v :=
  ⟨fun r hr => (h'.gpr r hr).trans (h.gpr r hr), h'.rd.trans h.rd, h'.wr.trans h.wr, h.frame.trans h'.frame⟩

theorem BF_disj {o l : Nat} (h₁ : 1600 ≤ o) (h₂ : o + l ≤ 3856 ∨ 4416 ≤ o) (h₃ : o + l ≤ 65536) :
    ∀ r ∈ BF S, Region.Disjoint ⟨at' S o, l⟩ r := fun r hr => by
  simp only [BF, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Offset.disjoint_base S h₁ (by omega_using [h₃])
  · exact Offset.disjoint S (by omega_using [h₂]) (by omega_using [h₃]) (by omega_using [])

theorem Big.sgv (F : From S sig idx dg π pkSeed a16 t₀) {u : State} (h : Big S t₀ u) {c : Nat} (hc : c < 35) :
    Ver.sgv u sig c = Ver.sgv t₀ sig c :=
  bytesAt_frame h.frame (fun r hr => (F.hss.sub_left (Offset.sub_base sig (by
    show c * 16 + 16 ≤ (35 + 9) * 16; omega_using [hc]))).sub_right (by
      simp only [BF, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Region.sub_prefix (by decide)
      · exact Offset.sub_base S (by decide))) (by decide)

/-- `From` of a state between groups. -/
theorem From.re (F : From S sig idx dg π pkSeed a16 t₀) {u : State} (h : Big S t₀ u) : From S sig idx dg π pkSeed a16 u where
  bx := (h.gpr _ (by decide)).trans F.bx
  r12 := (h.gpr _ (by decide)).trans F.r12
  r13 := (h.gpr _ (by decide)).trans F.r13
  hw := by rw [h.wr]; exact F.hw
  hsr := by rw [h.rd]; exact F.hsr
  hS := F.hS
  hfit := F.hfit
  hss := F.hss
  hidx := F.hidx
  hD := F.hD
  dig c hc := (frame_at h.frame (BF_disj (l := 1) (by rw [oDigits_eq]; omega_using []) (by rw [oDigits_eq]; omega_using [])
    (by rw [oDigits_eq]; omega_using [hc]))).trans (F.dig c hc)
  env := by
    have k : ∀ {o l : Nat} {x : List Byte}, bytesAt t₀.mem (at' S o) l = x → 1600 ≤ o → o + l ≤ 3856 ∨ 4416 ≤ o → o + l ≤ 65536 →
        bytesAt u.mem (at' S o) l = x := fun e h₁ h₂ h₃ =>
      (bytesAt_frame h.frame (BF_disj h₁ h₂ h₃) (by omega_using [h₃])).trans e
    have eA : ∀ k, Layout.laneA k = 3296 + 128 * k := fun _ => rfl
    have eB : ∀ k, Layout.laneB k = 3808 + 2208 * k := fun _ => rfl
    have en : sha2_128s.n = 16 := rfl
    refine ⟨?_, fun i hi => k (F.env.seedA i hi) ?_ ?_ ?_, fun i hi => k (F.env.seedB i hi) ?_ ?_ ?_,
      fun i hi => k (F.env.adrsA i hi) ?_ ?_ ?_, fun i hi => k (F.env.adrsB i hi) ?_ ?_ ?_⟩
    · exact (famOf sha2_128s).tab_frame F.env.rc h.frame fun q h₁ h₂ => BF_disj (l := 1) h₁ (by omega_using [h₂]) (by omega_using [h₂])
    all_goals simp only [eA, eB, en]; omega_using [hi]
  perm i hi := (frame_at h.frame (BF_disj (l := 1) (by rw [oPerm_eq]; omega_using []) (by rw [oPerm_eq]; omega_using [hi])
    (by rw [oPerm_eq]; omega_using [hi]))).trans (F.perm i hi)
  hπ := F.hπ

/-- `GG` of a state itself. -/
theorem GG.re {δ c₀ : Nat} {u : State} (h : GG V S a16 t₀ δ c₀ u) : GG V S a16 u δ c₀ u :=
  ⟨⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _⟩, h.rdy, h.sh, h.r11⟩

/-- `GG` and the rows through a write of the end of a chain. -/
theorem GG.far (H : Ok V) {δ c₀ c : Nat} (hc : c < 35) {u u' : State} (hb : u.gpr .rbx = S)
    (h : GG V S a16 u δ c₀ u) (hg : u'.gpr = u.gpr) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr)
    (hf : Frame [eR S c] u.mem u'.mem) :
    GG V S a16 u' δ c₀ u' ∧ Big S u u' ∧ ∀ r < 24, ∀ l < 4 * V.G, rw' V u' r l = rw' V u r l := by
  have hm := rows_le H
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have hδ := h.rdy.hδ
  have R : ∀ r < 24, ∀ l < 4 * V.G, rw' V u' r l = rw' V u r l := fun r hr l hl => by
    have := at_lt H hr hl
    unfold rw' rowW
    rw [hg, h.rdy.r8, hb, Offset.add_add]
    refine hf.readW (r := ⟨at' S (δ + V.at r l), 4⟩) (by simp [Region.Contains]) (fun q hq => ?_) (by decide)
    rw [List.mem_singleton.mp hq]
    exact Offset.disjoint S (by omega_using [this, hm, hδ]) (by omega_using [this, hm, hδ]) (by omega_using [hc])
  have s := fun k (hk : k < 8) => R 23 (by decide) k (Nat.lt_of_lt_of_le hk hG)
  refine ⟨⟨⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _⟩,
    ⟨hδ, by rw [hg]; exact h.rdy.r8, by rw [hg, hwr]; exact h.rdy.scr⟩,
    ⟨(s _ (by decide)).trans h.sh.w0, (s _ (by decide)).trans h.sh.w1, (s _ (by decide)).trans h.sh.w2, (s _ (by decide)).trans h.sh.pad,
      (s _ (by decide)).trans h.sh.len⟩, by rw [hg]; exact h.r11⟩, ⟨fun _ _ => by rw [hg], hrd, hwr, hf.sub fun q hq => ?_⟩, R⟩
  rw [List.mem_singleton.mp hq]
  exact ⟨⟨at' S 3856, 560⟩, .tail _ (.head _), Offset.sub S (by omega_using []) (by omega_using [hc])⟩

/-- After the ends of the lanes below `n`. -/
structure OL (V : Vec) (S sig : Addr) (idx : Nat) (dg : Nat → Byte) (π : Nat → Nat) (pkSeed a16 : List Byte) (t₀ : State)
    (δ c₀ n : Nat) (u : State) : Prop where
  big : Big S t₀ u
  gg : GG V S a16 u δ c₀ u
  r10 : u.gpr .r10 = BitVec.ofNat 64 n
  chs : ∀ l < 4 * V.G, rw' V u 21 l = BitVec.ofNat 32 (cOf π c₀ l) <<< 16
  vals : ∀ l < 4 * V.G, vb (col V (u.gpr .r8) u.mem l) 0 = fin pkSeed a16 idx dg t₀ sig (cOf π c₀ l)
  ends : Ends S sig idx dg π pkSeed a16 t₀ (c₀ + n) u.mem

theorem shr12 (c : Nat) (hc : c < 35) : ((BitVec.ofNat 32 c <<< 16 : Word).setWidth 64 >>> 12 : BitVec 64) = BitVec.ofNat 64 (c * 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega_using [hc]

/-- The lane's chain. -/
theorem outChain_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ n : Nat} (hn : n < 4 * V.G) {u : State}
    (h : OL V S sig idx dg π pkSeed a16 t₀ δ c₀ n u) : WP isa (.block [.mov32 .rax (.mem (V.lane 21))]) u fun u' =>
      OL V S sig idx dg π pkSeed a16 t₀ δ c₀ n u' ∧ u'.gpr .rax = (BitVec.ofNat 32 (cOf π c₀ n) <<< 16 : Word).setWidth 64 := by
  refine wp_mov32m (ea_lane u 21 h.r10) (inRegions_rw (h.gg.rdy.row H (at_lt H (by decide) hn))) fun u₁ w₁ => WP.block_nil ?_
  have q := urw (V := V) w₁ (by decide)
  have g := h.gg.upd H (F.re h.big) w₁ (by decide)
  refine ⟨⟨h.big.trans g.vb.big, g.re, (w₁.other _ (by decide)).trans h.r10, fun l hl => (q _ _).trans (h.chs l hl),
    fun l hl => (vb_congr (r' := 0) fun k _ => q (0 + k) l).trans (h.vals l hl), by rw [w₁.mem]; exact h.ends⟩, ?_⟩
  have e : (u.mem.readW (u.gpr .r8 + BitVec.ofNat 64 (V.at 21 n)) 32 : Word) = BitVec.ofNat 32 (cOf π c₀ n) <<< 16 := h.chs n hn
  rw [w₁.gpr, e]

theorem outRest_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ n : Nat} (hn : n < 4 * V.G) {u : State}
    (h : OL V S sig idx dg π pkSeed a16 t₀ δ c₀ n u) (hax : u.gpr .rax = (BitVec.ofNat 32 (cOf π c₀ n) <<< 16 : Word).setWidth 64) :
    WP isa (.block (([.shift .shr .rax 12, .alu .add .rax (.reg .rbx)] : List Instr) ++
      ((List.range 4).flatMap (fun w => [.mov32 .rcx (.mem (V.lane w)), .bswap32 .rcx,
        .store32 (at_ .rax (Layout.laneB 0 + 48 + 4 * w)) .rcx]) ++
      ([.alu .add .r10 (.imm 1), .alu .cmp .r10 (.imm (BitVec.ofNat 32 (4 * V.G)))] : List Instr)))) u fun u' =>
      OL V S sig idx dg π pkSeed a16 t₀ δ c₀ (n + 1) u' ∧ u'.zf = some (decide (n + 1 = 4 * V.G)) := by
  have hG : 4 * V.G ≤ 16 := by have := rowsLen H; omega_using [this]
  have hc := F.c_lt c₀ n
  generalize hcd : cOf π c₀ n = c at hax hc
  refine wp_shr (by decide) (by decide) fun u₁ w₁ => wp_add fun u₂ w₂ => ?_
  have Fu := F.re h.big
  have p₂ := (h.gg.upd H Fu w₁ (by decide)).upd H Fu w₂ (by decide)
  have q₂ : ∀ r l, rw' V u₂ r l = rw' V u r l := fun r l => by rw [urw w₂ (by decide), urw w₁ (by decide)]
  have a₂ : u₂.gpr .rax = at' S (c * 16) := by
    rw [w₂.gpr, w₁.gpr, w₁.other _ (by decide), hax, Fu.bx, shr12 c hc, BitVec.add_comm]
  have m₂ : u₂.mem = u.mem := by rw [w₂.mem, w₁.mem]
  have t₂ : u₂.gpr .r10 = BitVec.ofNat 64 n := by rw [w₂.other _ (by decide), w₁.other _ (by decide), h.r10]
  rw [show ∀ l : List Instr, [].append l = l from fun _ => rfl, WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (P := fun K v => Big S t₀ v ∧ GG V S a16 v δ c₀ v ∧ (∀ g, g ≠ .rcx → v.gpr g = u₂.gpr g) ∧
    (∀ r < 24, ∀ l < 4 * V.G, rw' V v r l = rw' V u₂ r l) ∧ Frame [eR S c] u₂.mem v.mem ∧
    ∀ w < K, v.mem.readW (at' S (3856 + c * 16) + BitVec.ofNat 64 (4 * w)) 32 = bswap32 (rw' V u₂ (0 + w) n)) 4
    ⟨h.big.trans p₂.vb.big, p₂.re, fun _ _ => rfl, fun _ _ _ _ => rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun w hw v ⟨b, p, g, R, f, W⟩ => ?_) fun u₃ ⟨b₃, p₃, g₃, R₃, f₃, W₃⟩ => ?_
  · refine wp_mov32m (ea_lane v w ((g _ (by decide)).trans t₂)) (inRegions_rw (p.rdy.row H (at_lt H (by omega_using [hw]) hn)))
      fun v₁ w₁ => wp_bswap32 fun v₂ w₂ => ?_
    have Fv := F.re b
    have p' := (p.upd H Fv w₁ (by decide)).upd H Fv w₂ (by decide)
    have b' := b.trans p'.vb.big
    have g' : ∀ g, g ≠ .rcx → v₂.gpr g = u₂.gpr g := fun q hq => by rw [w₂.other q hq, w₁.other q hq, g q hq]
    have m' : v₂.mem = v.mem := by rw [w₂.mem, w₁.mem]
    have hx : (v₂.gpr .rcx).setWidth 32 = bswap32 (rw' V u₂ (0 + w) n) := by
      rw [w₂.gpr, w₁.gpr, trunc_id, trunc_id, Nat.zero_add]; exact congrArg _ (R w (by omega_using [hw]) n hn)
    have ea : v₂.ea (at_ .rax (Layout.laneB 0 + 48 + 4 * w)) = at' S (3856 + c * 16) + BitVec.ofNat 64 (4 * w) := by
      rw [at_off, g' _ (by decide), a₂, Offset.add_add, Offset.add_add]
      exact congrArg _ (congrArg _ (by show c * 16 + (3808 + 2208 * 0 + 48 + 4 * w) = _; omega_using []))
    refine wp_store32 ea (by
      rw [Offset.add_add]; exact in_scr (F.re b').hw (by omega_using [hc, hw])) fun v₃ w₃ => WP.block_nil ?_
    have fr : Frame [eR S c] v₂.mem v₃.mem := by
      rw [w₃.mem]
      refine (frame_store (n := 4) _ rfl).sub fun q hq => ⟨_, List.mem_singleton_self _, ?_⟩
      rw [List.mem_singleton.mp hq]; exact Offset.sub_base _ (by omega_using [hw])
    obtain ⟨p₃, b₃, R₃⟩ := p'.re.far H hc (F.re b').bx (u' := v₃) w₃.gpr w₃.rd w₃.wr fr
    refine ⟨b'.trans b₃, p₃, fun q hq => by rw [w₃.gpr, g' q hq], fun r hr l hl => ?_, f.trans (by rw [← m']; exact fr), fun w' hw' => ?_⟩
    · rw [R₃ r hr l hl, urw w₂ (by decide), urw w₁ (by decide), R r hr l hl]
    · rw [w₃.mem, m', hx]
      by_cases e : w' = w
      · rw [e]; exact Mem.readW_writeW_self32 _ _ _
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [e]) (by omega_using [hw', hw]) (by omega_using [hw])) (by decide)]
        exact W w' (by omega_using [hw', e])
  refine wp_addi fun u₄ w₄ => wp_cmpi fun u₅ g₅ m₅ rd₅ wr₅ _ z₅ => WP.block_nil ?_
  have F₃ := F.re b₃
  have q₅ : ∀ r l, rw' V u₅ r l = rw' V u₄ r l := fun r l => by unfold rw'; rw [g₅, m₅]
  have p₅ := (p₃.upd H F₃ w₄ (by decide)).step H F₃ (u' := u₅) (fun _ _ => by rw [g₅]) rd₅ wr₅ (by rw [m₅]; exact Frame.refl _ _)
    fun k _ _ _ => q₅ _ _
  have Q : ∀ r < 24, ∀ l < 4 * V.G, rw' V u₅ r l = rw' V u r l := fun r hr l hl => by
    rw [q₅, urw w₄ (by decide), R₃ r hr l hl, q₂]
  have t₄ : u₄.gpr .r10 = BitVec.ofNat 64 (n + 1) := by
    rw [w₄.gpr, g₃ _ (by decide), t₂, show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 from by decide, ← BitVec.ofNat_add]
  have m₅' : u₅.mem = u₃.mem := m₅.trans w₄.mem
  have new : bytesAt u₅.mem (at' S (3856 + c * 16)) 16 = fin pkSeed a16 idx dg t₀ sig c := by
    rw [m₅', bytes_of_words (f := fun r => rw' V u₂ r n) (r := 0) W₃, ← hcd, ← h.vals n hn]
    exact vb_congr fun k _ => q₂ (0 + k) n
  refine ⟨⟨b₃.trans p₅.vb.big, p₅.re, by rw [g₅, t₄], fun l hl => (Q _ (by decide) l hl).trans (h.chs l hl),
      fun l hl => (vb_congr fun k hk => Q _ (by omega_using [hk]) l hl).trans (h.vals l hl), fun i hi hi' => ?_⟩, ?_⟩
  · by_cases e : π i = c
    · rw [e]; exact new
    · have hi'' : i < c₀ + n := by
        rcases Nat.lt_or_ge i (c₀ + n) with x | x
        · exact x
        · refine absurd ?_ e
          rw [← hcd]; exact congrArg π (by omega_using [x, hi, hi'])
      rw [m₅', ← h.ends i hi'' hi', ← m₂]
      refine bytesAt_frame f₃ (fun q hq => ?_) (by decide)
      rw [List.mem_singleton.mp hq]; exact eR_disj (F.hπ i hi') hc e
  · rw [z₅, t₄, sext_ofNat (by omega_using [hG]), zf_eq (by omega_using [hn, hG]) (by omega_using [hG])]

theorem outLane_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ n : Nat} (hn : n < 4 * V.G) {u : State}
    (h : OL V S sig idx dg π pkSeed a16 t₀ δ c₀ n u) : WP isa (.block V.voutLane) u fun u' =>
      OL V S sig idx dg π pkSeed a16 t₀ δ c₀ (n + 1) u' ∧ u'.zf = some (decide (n + 1 = 4 * V.G)) := by
  unfold Vec.voutLane
  rw [WP.block_append_iff]
  exact WP.mono (outChain_ok H F hn h) fun u₁ ⟨h₁, a₁⟩ => outRest_ok H F hn h₁ a₁

/-! ## A group -/

/-- Before the group from place `c₀`, or after the last. -/
structure GI (V : Vec) (S sig : Addr) (idx : Nat) (dg : Nat → Byte) (π : Nat → Nat) (pkSeed a16 : List Byte) (t₀ : State)
    (δ c₀ : Nat) (u : State) : Prop where
  big : Big S t₀ u
  gg : GG V S a16 u δ c₀ u
  ends : Ends S sig idx dg π pkSeed a16 t₀ c₀ u.mem

/-- The first lane. -/
theorem lane0_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ : Nat} (h : GG V S a16 t₀ δ c₀ t₀) :
    WP isa (.block [.mov32 .rsi (.imm 15), .mov32 .r10 (.imm 0)]) t₀ (PL V S sig idx dg π a16 t₀ δ c₀ 0) :=
  wp_mov32i fun u₁ w₁ => wp_mov32i fun u₂ w₂ => WP.block_nil
    ⟨(h.upd H F w₁ (by decide)).upd H F w₂ (by decide), by rw [w₂.other _ (by decide), w₁.gpr]; rfl, w₂.gpr,
      ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- The steps, from the least digit. -/
theorem steps_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ j : Nat} (hj : j ≤ 15) {u : State}
    (h : VI V S sig idx dg π pkSeed a16 t₀ δ c₀ j u) (hc : u.cf = some (decide (j < 15))) :
    WP isa (.ite .b (.loop V.vstep.inline .ne) (.block [])) u (VI V S sig idx dg π pkSeed a16 t₀ δ c₀ 15) := by
  refine WP.ite (M := isa) _ hc (fun c => count_wp (fun n hn s hs => vstep_ok H F hn hs) (of_decide_eq_true c) h) fun c => WP.block_nil ?_
  have := of_decide_eq_false c
  rw [show 15 = j by omega_using [this, hj]]; exact h

/-- From the steps to the ends of the group that `u` began. -/
theorem out0_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ : Nat} {u v : State} (h : GI V S sig idx dg π pkSeed a16 t₀ δ c₀ u)
    (h' : VI V S sig idx dg π pkSeed a16 u δ c₀ 15 v) :
    WP isa (.block [.mov32 .r10 (.imm 0)]) v (OL V S sig idx dg π pkSeed a16 t₀ δ c₀ 0) := by
  refine wp_mov32i fun v₁ w₁ => WP.block_nil ?_
  have p := h'.gg.upd H (F.re h.big) w₁ (by decide)
  have q := urw (V := V) w₁ (by decide)
  refine ⟨h.big.trans p.vb.big, p.re, w₁.gpr, fun l hl => (q _ _).trans (h'.lanes.chs l hl), fun l hl => ?_, fun i hi hi' => ?_⟩
  · refine ((vb_congr (r' := 0) fun k _ => q (0 + k) l).trans (h'.vals l hl)).trans ?_
    rw [h.big.sgv F (F.c_lt c₀ l), fin, dOf]
  · refine Eq.trans (bytesAt_frame p.vb.frame (fun r hr => ?_) (by decide)) (h.ends i hi hi')
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint_base S (by omega_using []) (by have := F.hπ i hi'; omega_using [this])

/-- The next group. -/
theorem next_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ : Nat} (hc₀ : c₀ < 35) {u : State}
    (h : OL V S sig idx dg π pkSeed a16 t₀ δ c₀ (4 * V.G) u) :
    WP isa (.block [.alu .add .r11 (.imm (BitVec.ofNat 32 (4 * V.G))), .alu .cmp .r11 (.imm 35)]) u fun u' =>
      GI V S sig idx dg π pkSeed a16 t₀ δ (c₀ + 4 * V.G) u' ∧ u'.cf = some (decide (c₀ + 4 * V.G < 35)) := by
  have hG : 4 * V.G ≤ 16 := by have := rowsLen H; omega_using [this]
  refine wp_addi fun u₁ w₁ => wp_cmpv fun u₂ r₂ g₂ _ c₂ => WP.block_nil ?_
  have t₁ : u₁.gpr .r11 = BitVec.ofNat 64 (c₀ + 4 * V.G) := by
    rw [w₁.gpr, h.gg.r11, sext_ofNat (by omega_using [hG]), ← BitVec.ofNat_add]
  have Fu := F.re h.big
  obtain ⟨a, b⟩ := h.gg.vb.step H Fu.bx h.gg.rdy (u' := u₂) (fun r hr => by
    rw [g₂]; refine w₁.other r fun e => ?_
    subst e; revert hr; decide) (r₂.rd.trans w₁.rd) (r₂.wr.trans w₁.wr) (by rw [r₂.mem, w₁.mem]; exact Frame.refl _ _)
  have q : ∀ r l, rw' V u₂ r l = rw' V u r l := fun r l => by
    unfold rw'; rw [g₂, r₂.mem, w₁.mem, w₁.other _ (by decide)]
  refine ⟨⟨h.big.trans a.big, ⟨⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _⟩, b,
    ⟨(q _ _).trans h.gg.sh.w0, (q _ _).trans h.gg.sh.w1, (q _ _).trans h.gg.sh.w2, (q _ _).trans h.gg.sh.pad, (q _ _).trans h.gg.sh.len⟩,
    by rw [g₂, t₁]⟩, by rw [r₂.mem, w₁.mem]; exact h.ends⟩, ?_⟩
  rw [c₂, t₁, show BitVec.signExtend 64 (35 : BitVec 32) = BitVec.ofNat 64 35 from by decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega_using [hc₀, hG]), Nat.mod_eq_of_lt (by decide)]

theorem group_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ : Nat} (hc₀ : c₀ < 35) {u : State}
    (h : GI V S sig idx dg π pkSeed a16 t₀ δ c₀ u) : WP isa V.vgroup.inline u fun u' =>
      GI V S sig idx dg π pkSeed a16 t₀ δ (c₀ + 4 * V.G) u' ∧ u'.cf = some (decide (c₀ + 4 * V.G < 35)) := by
  have h0 : 0 < 4 * V.G := by have := rowsLen H; omega_using [this]
  have Fu := F.re h.big
  exact WP.seq <| WP.mono (lane0_ok H Fu h.gg) fun _ h₁ =>
    WP.seq <| WP.mono (count_wp (fun n hn s hs => prepLane_ok H Fu hc₀ hn hs) h0 h₁) fun _ h₂ =>
    WP.seq <| WP.mono (prepEnd_ok H Fu h₂) fun _ ⟨h₃, c₃⟩ =>
    WP.seq <| WP.mono (steps_ok H Fu (dmin_le ..) h₃ c₃) fun _ h₄ =>
    WP.seq <| WP.mono (out0_ok H F h h₄) fun _ h₅ =>
    WP.seq <| WP.mono (count_wp (fun n hn s hs => outLane_ok H F hn hs) h0 h₅) fun _ h₆ => next_ok H F hc₀ h₆

end VG.Proof.SlhDsa.X86_64.WotsSha2.Ver
