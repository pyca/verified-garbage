module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Step
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Out
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the code before the steps of a group, apart from the steps' proof.

/-!
# SLH-DSA (SHA2) on x86-64: before the steps of a group of a signature's chains

`Vec.vpro` establishes `GG`, what every group has: the rows' address and the
words that all lanes share (`vpro_ok`). `Vec.vprepLane` lays out a lane: its
chain and digit from the tables, and its signature value (`prep_ok`).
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

/-! ## What the groups keep of the memory -/

theorem VB.byte {u : State} (h : VB S t₀ u) {o : Nat} (h₁ : 1600 ≤ o) (h₃ : o < 65536) :
    u.mem (at' S o) = t₀.mem (at' S o) := by
  refine frame_at h.frame fun r hr => ?_
  simp only [OF, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr; exact Offset.disjoint_base S h₁ (by omega_using [h₃])

theorem OF_sub : ∀ r ∈ OF S, Region.Sub r ⟨S, 2 ^ 16⟩ := fun r hr => by
  simp only [OF, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr; exact Region.sub_prefix (by decide)

theorem VB.sgv (F : From S sig idx dg π pkSeed a16 t₀) {u : State} (h : VB S t₀ u) {c : Nat} (hc : c < 35) :
    bytesAt u.mem (sig + BitVec.ofNat 64 (c * 16)) 16 = sgv t₀ sig c :=
  bytesAt_frame h.frame (fun r hr => (F.hss.sub_left (Offset.sub_base sig (by
    show c * 16 + 16 ≤ (35 + 9) * 16; omega_using [hc]))).sub_right (OF_sub r hr)) (by decide)

/-! ## The prologue -/

theorem word2' (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    (((b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 : BitVec 64) <<< 24).setWidth 32 : Word) =
      b7 ++ BitVec.ofNat 8 WOTS_HASH ++ (0 : Byte) ++ (0 : Byte) := by
  rw [show BitVec.ofNat 8 WOTS_HASH = (0 : Byte) from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp)
  omega

/-- How far the rows are from `S`. -/
def dl (S : Addr) : Nat :=
  (((S + BitVec.signExtend 64 (63 : BitVec 32)) &&& BitVec.signExtend 64 (BitVec.ofInt 32 (-64))) - S).toNat

/-- The registers that the code outside a hash changes. -/
abbrev vtmp : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r9, .r10, .r11]

theorem VB.up (H : Ok V) (hbx : t₀.gpr .rbx = S) {δ : Nat} {u u' : State} {d : Reg} {v : BitVec 64} (p : VB S t₀ u ∧ Rdy V δ u)
    (w : Upd u u' d v) (hd : d ∈ vtmp) : VB S t₀ u' ∧ Rdy V δ u' :=
  p.1.step H hbx p.2 (fun r hr => w.other r fun e => by
    subst e; revert hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) w.rd w.wr (by rw [w.mem]; exact Frame.refl _ _)

theorem VB.sm (H : Ok V) (hbx : t₀.gpr .rbx = S) {δ : Nat} {u u' : State} {r j : Nat} {v : Word} (p : VB S t₀ u ∧ Rdy V δ u)
    (e : RowSet V u u' r j v) : VB S t₀ u' ∧ Rdy V δ u' :=
  p.1.step H hbx p.2 (fun _ _ => by rw [e.gpr]) e.rd e.wr e.frame

/-- The rows' words through a change of a register. -/
theorem vrw {u u' : State} {d : Reg} {v : BitVec 64} (w : Upd u u' d v) (hd : d ∈ vtmp) (r j : Nat) : rw' V u' r j = rw' V u r j := by
  unfold rw'; rw [w.mem, w.other _ fun e => by subst e; revert hd; decide]

/-- Bytes 8 to 15 of the layer and tree addresses, as the code reads them. -/
def tree8 (a16 : List Byte) : BitVec 64 :=
  a16.getD 8 0 ++ a16.getD 9 0 ++ a16.getD 10 0 ++ a16.getD 11 0 ++ a16.getD 12 0 ++ a16.getD 13 0 ++ a16.getD 14 0 ++ a16.getD 15 0

/-- The rows' address, and the first two shared words. -/
theorem head_ok (H : Ok V) (hbx : t₀.gpr .rbx = S) (hsw : (⟨S, 2 ^ 16⟩ : Region) ∈ t₀.wr) (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64)
    (env : X86_64.Env sha2_128s t₀.mem S pkSeed a16) :
    WP isa (.block V.head) t₀ fun u => (VB S t₀ u ∧ Rdy V (dl S) u) ∧ (∀ g, g ∉ [Reg.rax, .rcx, .rdx, .r8] → u.gpr g = t₀.gpr g) ∧
      u.gpr .rax = tree8 a16 ∧ rw' V u 23 uW0 = a16.getD 3 0 ++ a16.getD 8 0 ++ a16.getD 9 0 ++ a16.getD 10 0 ∧
      rw' V u 23 uW1 = a16.getD 11 0 ++ a16.getD 12 0 ++ a16.getD 13 0 ++ a16.getD 14 0 := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have hw : ∀ k < 8, k < 4 * V.G := fun k hk => Nat.lt_of_lt_of_le hk hG
  have ha : ∀ k < 16, t₀.mem (at' S 3312 + BitVec.ofNat 64 k) = a16.getD k 0 := fun k hk =>
    bytesAt_get (env.adrsA 0 (by decide)) hk
  have hin : ∀ {o n : Nat}, o + n ≤ 2 ^ 16 → ∀ {u : State}, u.wr = t₀.wr → InRegions (u.rd ++ u.wr) (at' S o) n := fun h u e => by
    rw [e]; exact in_scr' hsw h
  unfold Vec.head
  refine wp_mov fun u₁ w₁ => wp_addi fun u₂ w₂ => wp_andi fun u₄ w₄ => ?_
  obtain ⟨δ, hδ, e⟩ := round64 S (by omega_using [hS])
  have eδ : dl S = δ := by
    rw [dl, e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hδ])]
  rw [eδ]
  have g₄ : ∀ r, r ≠ .r8 → u₄.gpr r = t₀.gpr r := fun r h₁ => by
    rw [w₄.other r h₁, w₂.other r h₁, w₁.other r h₁]
  have m₄ : u₄.mem = t₀.mem := by rw [w₄.mem, w₂.mem, w₁.mem]
  have r₄ : u₄.wr = t₀.wr := by rw [w₄.wr, w₂.wr, w₁.wr]
  have b₄ : u₄.gpr .rbx = S := (g₄ _ (by decide)).trans hbx
  have p₄ : VB S t₀ u₄ ∧ Rdy V δ u₄ := by
    refine ⟨⟨fun r hr => g₄ r ?_, by rw [w₄.rd, w₂.rd, w₁.rd], r₄, by rw [m₄]; exact Frame.refl _ _⟩, hδ, ?_, ?_⟩
    · rintro rfl; revert hr; decide
    · rw [b₄, w₄.gpr, w₂.gpr, w₁.gpr, hbx]; exact e
    · rw [b₄, r₄]
      have := in_scr hsw (o := 0) (n := 1632) (by decide)
      rwa [show S + BitVec.ofNat 64 0 = S from BitVec.add_zero _] at this
  refine wp_movm (a := at' S 3320) (by rw [at_off, b₄]; rfl) (hin (by decide) p₄.1.wr) fun u₅ w₅ => ?_
  refine wp_bswap fun u₆ w₆ => ?_
  have p₆ := VB.up H hbx (VB.up H hbx p₄ w₅ (by decide)) w₆ (by decide)
  have b₆ : u₆.gpr .rbx = S := (p₆.1.gpr _ (by decide)).trans hbx
  refine wp_movzx8 (a := at' S 3315) (by rw [at_off, b₆]; rfl) (hin (by decide) p₆.1.wr) fun u₇ w₇ => ?_
  refine wp_shl (by decide) (by decide) fun u₈ w₈ => wp_mov fun u₉ w₉ => wp_shr (by decide) (by decide) fun u₁₀ w₁₀ =>
    wp_or fun u₁₁ w₁₁ => ?_
  have p₁₁ := VB.up H hbx (VB.up H hbx (VB.up H hbx (VB.up H hbx (VB.up H hbx p₆ w₇ (by decide)) w₈ (by decide)) w₉ (by decide)) w₁₀
    (by decide)) w₁₁ (by decide)
  let f := fun k => a16.getD (8 + k) 0
  have hax : u₆.gpr .rax = f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5 ++ f 6 ++ f 7 := by
    rw [w₆.gpr, w₅.gpr, m₄]
    refine bswap64_get fun k hk => ?_
    rw [show at' S 3320 + BitVec.ofNat 64 k = at' S 3312 + BitVec.ofNat 64 (8 + k) by
      rw [Offset.add_add, Offset.add_add]; exact congrArg _ (congrArg _ (by omega_using []))]
    exact ha _ (by omega_using [hk])
  have hc : u₆.mem (at' S 3315) = a16.getD 3 0 := by
    rw [w₆.mem, w₅.mem, m₄, show at' S 3315 = at' S 3312 + BitVec.ofNat 64 3 from (Offset.add_add S 3312 3).symm]; exact ha 3 (by decide)
  have hcx : (u₁₁.gpr .rcx).setWidth 32 = a16.getD 3 0 ++ f 0 ++ f 1 ++ f 2 := by
    rw [w₁₁.gpr, w₁₀.gpr, w₉.gpr, w₈.other _ (by decide), w₇.other _ (by decide), hax, w₁₀.other _ (by decide),
      w₉.other _ (by decide), w₈.gpr, w₇.gpr, hc]
    exact word0 _ _ _ _ _ _ _ _ _
  have hax₁₁ : u₁₁.gpr .rax = u₆.gpr .rax := by
    rw [w₁₁.other _ (by decide), w₁₀.other _ (by decide), w₉.other _ (by decide), w₈.other _ (by decide), w₇.other _ (by decide)]
  refine wp_rowSet H p₁₁.2 (r := 23) (j := uW0) (by decide) (hw _ (by decide)) fun u₁₂ e₁₂ => ?_
  refine wp_mov fun u₁₃ w₁₃ => wp_shr (by decide) (by decide) fun u₁₄ w₁₄ => ?_
  have p₁₄ := VB.up H hbx (VB.up H hbx (VB.sm H hbx p₁₁ e₁₂) w₁₃ (by decide)) w₁₄ (by decide)
  have hdx : (u₁₄.gpr .rdx).setWidth 32 = f 3 ++ f 4 ++ f 5 ++ f 6 := by
    rw [w₁₄.gpr, w₁₃.gpr, e₁₂.gpr, hax₁₁, hax]; exact word1 _ _ _ _ _ _ _ _
  refine wp_rowSet H p₁₄.2 (r := 23) (j := uW1) (by decide) (hw _ (by decide)) fun u₁₅ e₁₅ => WP.block_nil ?_
  have R : ∀ k < 8, rw' V u₁₅ 23 k = if k = uW1 then f 3 ++ f 4 ++ f 5 ++ f 6 else
      if k = uW0 then a16.getD 3 0 ++ f 0 ++ f 1 ++ f 2 else rw' V u₁₁ 23 k := fun k hk => by
    have l := hw k hk
    have n : 23 < 24 := by decide
    rw [e₁₅.rw' n l, vrw w₁₄ (by decide), vrw w₁₃ (by decide), e₁₂.rw' n l, hdx, hcx]
    simp only [true_and]
  refine ⟨VB.sm H hbx p₁₄ e₁₅, fun g hg => ?_, ?_, R _ (by decide), R _ (by decide)⟩
  · have h₁ : g ≠ .rax := fun e => hg (by rw [e]; decide)
    have h₂ : g ≠ .rcx := fun e => hg (by rw [e]; decide)
    have h₃ : g ≠ .rdx := fun e => hg (by rw [e]; decide)
    have h₄ : g ≠ .r8 := fun e => hg (by rw [e]; decide)
    rw [e₁₅.gpr, w₁₄.other g h₃, w₁₃.other g h₃, e₁₂.gpr, w₁₁.other g h₂, w₁₀.other g h₃, w₉.other g h₃, w₈.other g h₂, w₇.other g h₂,
      w₆.other g h₁, w₅.other g h₁, g₄ g h₄]
  · rw [e₁₅.gpr, w₁₄.other _ (by decide), w₁₃.other _ (by decide), e₁₂.gpr, hax₁₁, hax]; rfl

theorem vpro_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) :
    WP isa (.block V.vpro) t₀ fun u => GG V S a16 t₀ (dl S) 0 u := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have hw : ∀ k < 8, k < 4 * V.G := fun k hk => Nat.lt_of_lt_of_le hk hG
  unfold Vec.vpro
  rw [WP.block_append_iff]
  refine WP.mono (head_ok H F.bx F.hw F.hS F.env) fun u₁₅ ⟨p₁₅, _, hax, h0, h1⟩ => ?_
  refine wp_shl (by decide) (by decide) fun u₁₆ w₁₆ => ?_
  have p₁₆ := VB.up H F.bx p₁₅ w₁₆ (by decide)
  have hx2 : (u₁₆.gpr .rax).setWidth 32 = a16.getD 15 0 ++ BitVec.ofNat 8 WOTS_HASH ++ (0 : Byte) ++ (0 : Byte) := by
    rw [w₁₆.gpr, hax]; exact word2' _ _ _ _ _ _ _ _
  refine wp_rowSet H p₁₆.2 (r := 23) (j := uW2) (by decide) (hw _ (by decide)) fun u₁₇ e₁₇ => ?_
  refine wp_mov32i fun u₁₈ w₁₈ => ?_
  have p₁₈ := VB.up H F.bx (VB.sm H F.bx p₁₆ e₁₇) w₁₈ (by decide)
  refine wp_rowSet H p₁₈.2 (r := 23) (j := uPad) (by decide) (hw _ (by decide)) fun u₁₉ e₁₉ => ?_
  refine wp_mov32i fun u₂₀ w₂₀ => ?_
  have p₂₀ := VB.up H F.bx (VB.sm H F.bx p₁₈ e₁₉) w₂₀ (by decide)
  refine wp_rowSet H p₂₀.2 (r := 23) (j := uLen) (by decide) (hw _ (by decide)) fun u₂₁ e₂₁ => ?_
  refine wp_mov32i fun u₂₂ w₂₂ => WP.block_nil ?_
  have p₂₂ := VB.up H F.bx (VB.sm H F.bx p₂₀ e₂₁) w₂₂ (by decide)
  have R : ∀ k < 8, rw' V u₂₂ 23 k = if k = uLen then 816 else if k = uPad then 0x8000 else
      if k = uW2 then a16.getD 15 0 ++ BitVec.ofNat 8 WOTS_HASH ++ (0 : Byte) ++ (0 : Byte) else rw' V u₁₅ 23 k := fun k hk => by
    have l := hw k hk
    have n : 23 < 24 := by decide
    rw [vrw w₂₂ (by decide), e₂₁.rw' n l, vrw w₂₀ (by decide), e₁₉.rw' n l, vrw w₁₈ (by decide), e₁₇.rw' n l, vrw w₁₆ (by decide),
      w₂₀.gpr, w₁₈.gpr, hx2]
    simp only [true_and, trunc_id]
  exact ⟨p₂₂.1, p₂₂.2, ⟨(R _ (by decide)).trans h0, (R _ (by decide)).trans h1, R _ (by decide), R _ (by decide), R _ (by decide)⟩, w₂₂.gpr⟩

/-! ## A lane -/

/-- The least digit of the lanes below `n`, or 15. -/
def dmin (dg : Nat → Byte) (π : Nat → Nat) (c₀ : Nat) : Nat → Nat
  | 0 => 15
  | n + 1 => min (dmin dg π c₀ n) (dOf dg π c₀ n)

theorem dmin_le (n c₀ : Nat) : dmin dg π c₀ n ≤ 15 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (Nat.min_le_left _ _) ih

theorem dmin_dig {n c₀ : Nat} : ∀ l < n, dmin dg π c₀ n ≤ dOf dg π c₀ l := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro l hl
    by_cases c : l = n
    · subst c; exact Nat.min_le_right _ _
    · exact Nat.le_trans (Nat.min_le_left _ _) (ih l (by omega_using [hl, c]))

/-- After the lanes below `n`. -/
structure PL (V : Vec) (S sig : Addr) (idx : Nat) (dg : Nat → Byte) (π : Nat → Nat) (a16 : List Byte) (t₀ : State)
    (δ c₀ n : Nat) (u : State) : Prop where
  gg : GG V S a16 t₀ δ c₀ u
  rsi : u.gpr .rsi = BitVec.ofNat 64 (dmin dg π c₀ n)
  r10 : u.gpr .r10 = BitVec.ofNat 64 n
  lanes : Lanes V sig idx dg π t₀ c₀ n u
  vals : ∀ l < n, vb (col V (u.gpr .r8) u.mem l) 0 = sgv t₀ sig (cOf π c₀ l)

theorem ea_tab (s : State) {c o : Nat} (hb : s.gpr .rbx = S) (hc : s.gpr .rax = BitVec.ofNat 64 c) :
    s.ea { base := .rbx, index := some .rax, scale := 1, disp := (o : Int) } = at' S (o + c) := by
  have e : BitVec.ofInt 64 (o : Int) = BitVec.ofNat 64 o := BitVec.ofInt_natCast ..
  simp only [State.ea, hb, hc, e, BitVec.mul_one]
  rw [Offset.add_add]
  exact congrArg _ (congrArg _ (Nat.add_comm ..))

theorem byte64 {b : Byte} {n : Nat} (h : b.toNat = n) : b.setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]

/-- A lane's chain. -/
theorem laneChain_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ n : Nat} (hc₀ : c₀ < 35) (hn : n < 4 * V.G) {u : State}
    (h : GG V S a16 t₀ δ c₀ u) (h10 : u.gpr .r10 = BitVec.ofNat 64 n) :
    WP isa (.block vlaneChain) u fun u' => GG V S a16 t₀ δ c₀ u' ∧ u'.gpr .rax = BitVec.ofNat 64 (cOf π c₀ n) ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → u'.gpr g = u.gpr g) ∧ ∀ r j, rw' V u' r j = rw' V u r j := by
  have hG : 4 * V.G ≤ 16 := by have := rowsLen H; omega_using [this]
  unfold vlaneChain
  refine wp_mov fun u₁ w₁ => wp_add fun u₂ w₂ => wp_mov32i fun u₃ w₃ => wp_cmp fun u₄ g₄ m₄ rd₄ wr₄ _ cf₄ zf₄ =>
    wp_cmova cf₄ zf₄ fun u₅ w₅ => ?_
  have e₁ : u₃.gpr .rax = BitVec.ofNat 64 (c₀ + n) := by
    rw [w₃.other _ (by decide), w₂.gpr, w₁.gpr, w₁.other _ (by decide), h.r11, h10, ← BitVec.ofNat_add]
  have e₂ : u₃.gpr .rcx = BitVec.ofNat 64 34 := by rw [w₃.gpr]; decide
  have x₅ : u₅.gpr .rax = BitVec.ofNat 64 (min (c₀ + n) 34) := by
    rw [w₅.gpr, g₄, e₁, e₂, zf_eq (by omega_using [hc₀, hG, hn]) (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_using [hc₀, hG, hn]), Nat.mod_eq_of_lt (by decide)]
    by_cases c : 34 < c₀ + n
    · rw [Nat.min_eq_right (Nat.le_of_lt c)]
      simp [show ¬ c₀ + n < 34 by omega_using [c], show ¬ c₀ + n = 34 by omega_using [c]]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt c)]
      by_cases c' : c₀ + n = 34
      · simp [c']
      · simp [show c₀ + n < 34 by omega_using [c, c']]
  have p₃ := ((h.upd H F w₁ (by decide)).upd H F w₂ (by decide)).upd H F w₃ (by decide)
  have q₄ : ∀ r j, rw' V u₄ r j = rw' V u₃ r j := fun r j => by unfold rw'; rw [g₄, m₄]
  have p₄ := p₃.step H F (u' := u₄) (fun _ _ => by rw [g₄]) rd₄ wr₄ (by rw [m₄]; exact Frame.refl _ _) fun k _ _ _ => q₄ _ _
  have p₅ := p₄.upd H F w₅ (by decide)
  refine wp_movzx8 (ea_tab (o := Impl.SlhDsa.X86_64.Verify.oPerm) u₅ (p₅.bx F) x₅)
    (by rw [p₅.vb.wr]; exact in_scr' F.hw (by rw [oPerm_eq]; omega_using [])) fun u₆ w₆ => WP.block_nil ?_
  refine ⟨p₅.upd H F w₆ (by decide), ?_, fun g h₁ h₂ => ?_, fun r j => ?_⟩
  · rw [w₆.gpr, p₅.vb.byte (by rw [oPerm_eq]; omega_using []) (by rw [oPerm_eq]; omega_using []),
      F.perm _ (by omega_using [])]
    exact byte64 (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (F.c_lt c₀ n) (by decide)))
  · rw [w₆.other g h₁, w₅.other g h₁, g₄, w₃.other g h₂, w₂.other g h₁, w₁.other g h₁]
  · rw [urw w₆ (by decide), urw w₅ (by decide), q₄, urw w₃ (by decide), urw w₂ (by decide), urw w₁ (by decide)]

/-- A lane's digit and addresses. -/
theorem laneAdrs_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ n : Nat} (hn : n < 4 * V.G) {u : State}
    (h : GG V S a16 t₀ δ c₀ u) (h10 : u.gpr .r10 = BitVec.ofNat 64 n) (hax : u.gpr .rax = BitVec.ofNat 64 (cOf π c₀ n))
    (hsi : u.gpr .rsi = BitVec.ofNat 64 (dmin dg π c₀ n)) :
    WP isa (.block V.vlaneAdrs) u fun u' => GG V S a16 t₀ δ c₀ u' ∧ u'.gpr .rax = BitVec.ofNat 64 (cOf π c₀ n) ∧
      u'.gpr .r10 = BitVec.ofNat 64 n ∧ u'.gpr .rsi = BitVec.ofNat 64 (dmin dg π c₀ (n + 1)) ∧
      ∀ r < 24, ∀ l < 4 * V.G, rw' V u' r l = if r = 20 ∧ l = n then BitVec.ofNat 32 idx <<< 16 else
        if r = 21 ∧ l = n then BitVec.ofNat 32 (cOf π c₀ n) <<< 16 else if r = 22 ∧ l = n then -BitVec.ofNat 32 (dOf dg π c₀ n) else
        rw' V u r l := by
  have hc := F.c_lt c₀ n
  have hd := F.d_le c₀ n
  have hm := dmin_le (dg := dg) (π := π) n c₀
  unfold Vec.vlaneAdrs
  refine wp_movzx8 (ea_tab (o := Layout.oDigits) u (h.bx F) hax)
    (by rw [h.vb.wr]; exact in_scr' F.hw (by rw [oDigits_eq]; omega_using [hc])) fun u₁ w₁ => ?_
  have p₁ := h.upd H F w₁ (by decide)
  have c₁ : u₁.gpr .rcx = BitVec.ofNat 64 (dOf dg π c₀ n) := by
    rw [w₁.gpr, h.vb.byte (by rw [oDigits_eq]; omega_using []) (by rw [oDigits_eq]; omega_using [hc]),
      F.dig _ hc]
    exact byte64 rfl
  refine wp_cmp fun u₂ g₂ m₂ rd₂ wr₂ _ cf₂ zf₂ => wp_cmova cf₂ zf₂ fun u₃ w₃ => ?_
  have q₂ : ∀ r j, rw' V u₂ r j = rw' V u₁ r j := fun r j => by unfold rw'; rw [g₂, m₂]
  have p₂ := p₁.step H F (u' := u₂) (fun _ _ => by rw [g₂]) rd₂ wr₂ (by rw [m₂]; exact Frame.refl _ _) fun k _ _ _ => q₂ _ _
  have p₃ := p₂.upd H F w₃ (by decide)
  have s₃ : u₃.gpr .rsi = BitVec.ofNat 64 (dmin dg π c₀ (n + 1)) := by
    rw [w₃.gpr, g₂, w₁.other _ (by decide), hsi, c₁, zf_eq (by omega_using [hm]) (by omega_using [hd]), BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hm]), Nat.mod_eq_of_lt (by omega_using [hd])]
    show _ = BitVec.ofNat 64 (min (dmin dg π c₀ n) (dOf dg π c₀ n))
    generalize dmin dg π c₀ n = a; generalize dOf dg π c₀ n = b
    by_cases c : b < a
    · rw [Nat.min_eq_right (Nat.le_of_lt c)]
      simp [show ¬ a < b by omega_using [c], show ¬ a = b by omega_using [c]]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt c)]
      by_cases c' : a = b
      · simp [c']
      · simp [show a < b by omega_using [c, c']]
  refine wp_mov32i fun u₄ w₄ => wp_sub fun u₅ w₅ => ?_
  have p₅ := (p₃.upd H F w₄ (by decide)).upd H F w₅ (by decide)
  have g₅ : ∀ g, g ≠ .rcx → g ≠ .rsi → g ≠ .rdx → u₅.gpr g = u.gpr g := fun g a b c => by
    rw [w₅.other g c, w₄.other g c, w₃.other g b, g₂, w₁.other g a]
  have t₅ : u₅.gpr .r10 = BitVec.ofNat 64 n := (g₅ _ (by decide) (by decide) (by decide)).trans h10
  have v₅ : (u₅.gpr .rdx).setWidth 32 = -BitVec.ofNat 32 (dOf dg π c₀ n) := by
    rw [w₅.gpr, w₄.gpr, w₄.other _ (by decide), w₃.other _ (by decide), g₂, c₁]
    generalize dOf dg π c₀ n = b at hd
    revert b; decide
  refine wp_rowSetAt H p₅.rdy (r := 22) (j := n) (by decide) hn (ea_lane _ _ t₅) fun u₆ e₆ => ?_
  have p₆ := p₅.same H F e₆ fun c => absurd c (by decide)
  refine wp_mov fun u₇ w₇ => wp_shl (by decide) (by decide) fun u₈ w₈ => ?_
  have p₈ := (p₆.upd H F w₇ (by decide)).upd H F w₈ (by decide)
  have g₈ : ∀ g, g ≠ .rcx → g ≠ .rsi → g ≠ .rdx → u₈.gpr g = u.gpr g := fun g a b c => by
    rw [w₈.other g a, w₇.other g a, e₆.gpr, g₅ g a b c]
  have v₈ : (u₈.gpr .rcx).setWidth 32 = BitVec.ofNat 32 (cOf π c₀ n) <<< 16 := by
    rw [w₈.gpr, w₇.gpr, e₆.gpr, g₅ _ (by decide) (by decide) (by decide), hax]; exact shl16_trunc _
  refine wp_rowSetAt H p₈.rdy (r := 21) (j := n) (by decide) hn (ea_lane _ _ ((g₈ _ (by decide) (by decide) (by decide)).trans h10)) fun u₉ e₉ => ?_
  have p₉ := p₈.same H F e₉ fun c => absurd c (by decide)
  refine wp_mov fun u₁₀ w₁₀ => wp_shl (by decide) (by decide) fun u₁₁ w₁₁ => ?_
  have p₁₁ := (p₉.upd H F w₁₀ (by decide)).upd H F w₁₁ (by decide)
  have g₁₁ : ∀ g, g ≠ .rcx → g ≠ .rsi → g ≠ .rdx → u₁₁.gpr g = u.gpr g := fun g a b c => by
    rw [w₁₁.other g a, w₁₀.other g a, e₉.gpr, g₈ g a b c]
  have v₁₁ : (u₁₁.gpr .rcx).setWidth 32 = BitVec.ofNat 32 idx <<< 16 := by
    rw [w₁₁.gpr, w₁₀.gpr, p₉.vb.gpr _ (by decide), F.r12]; exact shl16_trunc _
  refine wp_rowSetAt H p₁₁.rdy (r := 20) (j := n) (by decide) hn (ea_lane _ _ ((g₁₁ _ (by decide) (by decide) (by decide)).trans h10)) fun u₁₂ e₁₂ =>
    WP.block_nil ⟨p₁₁.same H F e₁₂ fun c => absurd c (by decide), ?_, ?_, ?_, fun r hr l hl => ?_⟩
  · rw [e₁₂.gpr, g₁₁ _ (by decide) (by decide) (by decide), hax]
  · rw [e₁₂.gpr, g₁₁ _ (by decide) (by decide) (by decide), h10]
  · rw [e₁₂.gpr, w₁₁.other _ (by decide), w₁₀.other _ (by decide), e₉.gpr, w₈.other _ (by decide), w₇.other _ (by decide), e₆.gpr,
      w₅.other _ (by decide), w₄.other _ (by decide), s₃]
  · rw [e₁₂.rw' hr hl, urw w₁₁ (by decide), urw w₁₀ (by decide), e₉.rw' hr hl, urw w₈ (by decide), urw w₇ (by decide), e₆.rw' hr hl,
      urw w₅ (by decide), urw w₄ (by decide), urw w₃ (by decide), q₂, urw w₁ (by decide), v₅, v₈, v₁₁]

/-- The words of the signature's value, to rows 0 to 3 and 16 to 19. -/
theorem laneVal_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ n c : Nat} (hn : n < 4 * V.G) (hc : c < 35) {u : State}
    (h : GG V S a16 t₀ δ c₀ u) (h10 : u.gpr .r10 = BitVec.ofNat 64 n) (hax : u.gpr .rax = sig + BitVec.ofNat 64 (c * 16)) :
    WP isa (.block ((List.range 4).flatMap fun w => [.mov32 .rcx (.mem (at_ .rax (4 * w))), .bswap32 .rcx,
      .store32 (V.lane w) .rcx, .store32 (V.lane (16 + w)) .rcx])) u fun u' => GG V S a16 t₀ δ c₀ u' ∧
      (∀ g, g ≠ .rcx → u'.gpr g = u.gpr g) ∧ ∀ r < 24, ∀ l < 4 * V.G, rw' V u' r l =
        if l = n ∧ r < 4 then seedW (sgv t₀ sig c) r else if l = n ∧ 16 ≤ r ∧ r < 20 then seedW (sgv t₀ sig c) (r - 16) else rw' V u r l := by
  refine WP.mono (wp_range_flatMap (P := fun K v => GG V S a16 t₀ δ c₀ v ∧ (∀ g, g ≠ .rcx → v.gpr g = u.gpr g) ∧
    ∀ r < 24, ∀ l < 4 * V.G, rw' V v r l = if l = n ∧ r < K then seedW (sgv t₀ sig c) r else
      if l = n ∧ 16 ≤ r ∧ r < 16 + K then seedW (sgv t₀ sig c) (r - 16) else rw' V u r l) 4
    ⟨h, fun _ _ => rfl, fun r _ l _ => by rw [ite_eq_right (by omega_using []), ite_eq_right (by omega_using [])]⟩
    fun w hw v ⟨p, g, R⟩ => ?_) fun _ h => h
  have hs := p.vb.sgv F hc
  have hl : 16 * c + 16 ≤ sha2_128s.xmssSigLen := by show _ ≤ (35 + 9) * 16; omega_using [hc]
  have ea : v.ea (at_ .rax (4 * w)) = sig + BitVec.ofNat 64 (c * 16 + 4 * w) := by rw [at_off, g _ (by decide), hax, Offset.add_add]
  refine wp_mov32m ea ?_ fun v₁ w₁ => wp_bswap32 fun v₂ w₂ => ?_
  · refine ⟨_, List.mem_append_left _ (by rw [p.vb.rd]; exact F.hsr), Offset.contains_base _ (by omega_using [hl, hw]) (by omega_using [hc, hw])⟩
  have p₂ := (p.upd H F w₁ (by decide)).upd H F w₂ (by decide)
  have hx : (v₂.gpr .rcx).setWidth 32 = seedW (sgv t₀ sig c) w := by
    rw [w₂.gpr, w₁.gpr, trunc_id, trunc_id]
    refine bswap32_get (f := fun k => (sgv t₀ sig c).getD (4 * w + k) 0) fun k hk => ?_
    rw [Offset.add_add, Nat.add_assoc, ← Offset.add_add]
    exact bytesAt_get hs (by omega_using [hw, hk])
  have t₂ : v₂.gpr .r10 = BitVec.ofNat 64 n := by
    rw [w₂.other _ (by decide), w₁.other _ (by decide), g _ (by decide), h10]
  refine wp_rowSetAt H p₂.rdy (r := w) (j := n) (by omega_using [hw]) hn (ea_lane _ _ t₂) fun v₃ e₃ => ?_
  have p₃ := p₂.same H F e₃ fun c => by omega_using [c, hw]
  refine wp_rowSetAt H p₃.rdy (r := 16 + w) (j := n) (by omega_using [hw]) hn (ea_lane _ _ (by rw [e₃.gpr]; exact t₂)) fun v₄ e₄ => WP.block_nil ?_
  refine ⟨p₃.same H F e₄ fun c => by omega_using [c, hw], fun q hq => by rw [e₄.gpr, e₃.gpr, w₂.other q hq, w₁.other q hq, g q hq],
    fun r hr l hl => ?_⟩
  rw [e₄.rw' hr hl, e₃.gpr, e₃.rw' hr hl, urw w₂ (by decide), urw w₁ (by decide), R r hr l hl, hx]
  by_cases a : l = n
  · by_cases b : r = w
    · rw [ite_eq_right (by omega_using [b, hw]), ite_eq_left ⟨b, a⟩, ite_eq_left ⟨a, by omega_using [b]⟩, b]
    · by_cases b' : r = 16 + w
      · rw [ite_eq_left ⟨b', a⟩, ite_eq_right (c := l = n ∧ r < w + 1) (by omega_using [b', hw]), ite_eq_left ⟨a, by omega_using [b'], by omega_using [b']⟩]
        exact congrArg _ (by omega_using [b'])
      · rw [ite_eq_right (fun x => b' x.1), ite_eq_right (fun x => b x.1)]
        by_cases d : r < w
        · rw [ite_eq_left ⟨a, d⟩, ite_eq_left ⟨a, by omega_using [d]⟩]
        · rw [ite_eq_right (fun x => d x.2), ite_eq_right (c := l = n ∧ r < w + 1) (by omega_using [d, b])]
          by_cases d' : 16 ≤ r ∧ r < 16 + w
          · rw [ite_eq_left ⟨a, d'⟩, ite_eq_left ⟨a, d'.1, by omega_using [d']⟩]
          · rw [ite_eq_right (fun x => d' x.2), ite_eq_right (by omega_using [d', b'])]
  · rw [ite_eq_right (fun x => a x.2), ite_eq_right (fun x => a x.2), ite_eq_right (fun x => a x.1), ite_eq_right (fun x => a x.1),
      ite_eq_right (fun x => a x.1), ite_eq_right (fun x => a x.1)]

theorem shl4 {c : Nat} (hc : c < 35) : BitVec.ofNat 64 c <<< 4 = BitVec.ofNat 64 (c * 16) := by
  revert c; decide

/-- After the chain's number: the rest of a lane. -/
theorem laneRest_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ n : Nat} (hn : n < 4 * V.G) {u₀ u : State}
    (h : PL V S sig idx dg π a16 t₀ δ c₀ n u₀) (p : GG V S a16 t₀ δ c₀ u) (hax : u.gpr .rax = BitVec.ofNat 64 (cOf π c₀ n))
    (g : ∀ g, g ≠ .rax → g ≠ .rcx → u.gpr g = u₀.gpr g) (R : ∀ r j, rw' V u r j = rw' V u₀ r j) :
    WP isa (.block (V.vlaneAdrs ++ (([.shift .shl .rax 4, .alu .add .rax (.reg .r13)] : List Instr) ++
      ((List.range 4).flatMap (fun w => [.mov32 .rcx (.mem (at_ .rax (4 * w))), .bswap32 .rcx,
        .store32 (V.lane w) .rcx, .store32 (V.lane (16 + w)) .rcx]) ++
      ([.alu .add .r10 (.imm 1), .alu .cmp .r10 (.imm (BitVec.ofNat 32 (4 * V.G)))] : List Instr))))) u fun u' =>
      PL V S sig idx dg π a16 t₀ δ c₀ (n + 1) u' ∧ u'.zf = some (decide (n + 1 = 4 * V.G)) := by
  have hG : 4 * V.G ≤ 16 := by have := rowsLen H; omega_using [this]
  have hc := F.c_lt c₀ n
  rw [WP.block_append_iff]
  refine WP.mono (laneAdrs_ok H F hn p ((g _ (by decide) (by decide)).trans h.r10) hax ((g _ (by decide) (by decide)).trans h.rsi))
    fun u₁ ⟨p₁, a₁, t₁, s₁, R₁⟩ => ?_
  refine wp_shl (by decide) (by decide) fun u₂ w₂ => wp_add fun u₃ w₃ => ?_
  have p₃ := (p₁.upd H F w₂ (by decide)).upd H F w₃ (by decide)
  have a₃ : u₃.gpr .rax = sig + BitVec.ofNat 64 (cOf π c₀ n * 16) := by
    rw [w₃.gpr, w₂.gpr, w₂.other _ (by decide), a₁, p₁.vb.gpr _ (by decide), F.r13, shl4 hc, BitVec.add_comm]
  have t₃ : u₃.gpr .r10 = BitVec.ofNat 64 n := by rw [w₃.other _ (by decide), w₂.other _ (by decide), t₁]
  rw [show ∀ l : List Instr, [].append l = l from fun _ => rfl]
  rw [WP.block_append_iff]
  refine WP.mono (laneVal_ok H F hn hc p₃ t₃ a₃) fun u₄ ⟨p₄, g₄, R₄⟩ => ?_
  refine wp_addi fun u₅ w₅ => wp_cmpi fun u₆ g₆ m₆ rd₆ wr₆ _ z₆ => WP.block_nil ?_
  have p₅ := p₄.upd H F w₅ (by decide)
  have q₆ : ∀ r j, rw' V u₆ r j = rw' V u₅ r j := fun r j => by unfold rw'; rw [g₆, m₆]
  have t₅ : u₅.gpr .r10 = BitVec.ofNat 64 (n + 1) := by
    rw [w₅.gpr, g₄ _ (by decide), t₃, show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 from by decide, ← BitVec.ofNat_add]
  have Q : ∀ r < 24, ∀ l < 4 * V.G, rw' V u₆ r l = if l = n ∧ r < 4 then seedW (sgv t₀ sig (cOf π c₀ n)) r else
      if l = n ∧ 16 ≤ r ∧ r < 20 then seedW (sgv t₀ sig (cOf π c₀ n)) (r - 16) else
      if r = 20 ∧ l = n then BitVec.ofNat 32 idx <<< 16 else
      if r = 21 ∧ l = n then BitVec.ofNat 32 (cOf π c₀ n) <<< 16 else if r = 22 ∧ l = n then -BitVec.ofNat 32 (dOf dg π c₀ n) else
      rw' V u₀ r l := fun r hr l hl => by
    rw [q₆, urw w₅ (by decide), R₄ r hr l hl, urw w₃ (by decide), urw w₂ (by decide), R₁ r hr l hl, R]
  have old : ∀ r < 24, ∀ l < n, rw' V u₆ r l = rw' V u₀ r l := fun r hr l hl => by
    have : l ≠ n := Nat.ne_of_lt hl
    rw [Q r hr l (Nat.lt_trans hl hn), ite_eq_right (fun x => this x.1), ite_eq_right (fun x => this x.1), ite_eq_right (fun x => this x.2),
      ite_eq_right (fun x => this x.2), ite_eq_right (fun x => this x.2)]
  have len : (sgv t₀ sig (cOf π c₀ n)).length = 16 := by simp [sgv, bytesAt]
  refine ⟨⟨p₅.step H F (fun _ _ => by rw [g₆]) rd₆ wr₆ (by rw [m₆]; exact Frame.refl _ _) fun k _ _ _ => q₆ _ _, ?_, by rw [g₆, t₅],
    ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, fun l hl => ?_⟩, ?_⟩
  · rw [g₆, w₅.other _ (by decide), g₄ _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide), s₁]
  · by_cases c : l = n
    · subst c; rw [Q _ (by decide) _ hn]; simp
    · rw [old _ (by decide) l (by omega_using [hl, c])]; exact h.lanes.kps l (by omega_using [hl, c])
  · by_cases c : l = n
    · subst c; rw [Q _ (by decide) _ hn]; simp
    · rw [old _ (by decide) l (by omega_using [hl, c])]; exact h.lanes.chs l (by omega_using [hl, c])
  · by_cases c : l = n
    · subst c; rw [Q _ (by decide) _ hn]; simp
    · rw [old _ (by decide) l (by omega_using [hl, c])]; exact h.lanes.digs l (by omega_using [hl, c])
  · by_cases c : l = n
    · subst c
      refine Eq.trans (vb_congr (r' := 0) (m' := fun k => rw' V u₆ (16 + k) l) fun k _ => by rw [Nat.zero_add]) (vb_seed len fun w hw => ?_)
      show rw' V u₆ (16 + w) l = _
      rw [Q _ (by omega_using [hw]) l hn, ite_eq_right (by omega_using []), ite_eq_left ⟨rfl, by omega_using [], by omega_using [hw]⟩, Nat.add_sub_cancel_left]
    · exact (vb_congr fun k hk => old _ (by omega_using [hk]) l (by omega_using [hl, c])).trans (h.lanes.sigs l (by omega_using [hl, c]))
  · by_cases c : l = n
    · subst c
      refine vb_seed len fun w hw => ?_
      show rw' V u₆ w l = _
      rw [Q _ (by omega_using [hw]) l hn, ite_eq_left ⟨rfl, hw⟩]
    · exact (vb_congr fun k hk => old _ (by omega_using [hk]) l (by omega_using [hl, c])).trans (h.vals l (by omega_using [hl, c]))
  · rw [z₆, t₅, sext_ofNat (by omega_using [hG]), zf_eq (by omega_using [hn, hG]) (by omega_using [hG])]

/-- A lane. -/
theorem prepLane_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ n : Nat} (hc₀ : c₀ < 35) (hn : n < 4 * V.G) {u : State}
    (h : PL V S sig idx dg π a16 t₀ δ c₀ n u) : WP isa (.block V.vprepLane) u fun u' =>
      PL V S sig idx dg π a16 t₀ δ c₀ (n + 1) u' ∧ u'.zf = some (decide (n + 1 = 4 * V.G)) := by
  unfold Vec.vprepLane
  rw [WP.block_append_iff]
  exact WP.mono (laneChain_ok H F hc₀ hn h.gg h.r10) fun u₁ ⟨p₁, a₁, g₁, R₁⟩ => laneRest_ok H F hn h p₁ a₁ g₁ R₁

/-- The first step's words. -/
theorem prepEnd_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ : Nat} {u : State}
    (h : PL V S sig idx dg π a16 t₀ δ c₀ (4 * V.G) u) : WP isa (.block V.setStep) u fun u' =>
      VI V S sig idx dg π pkSeed a16 t₀ δ c₀ (dmin dg π c₀ (4 * V.G)) u' ∧ u'.cf = some (decide (dmin dg π c₀ (4 * V.G) < 15)) :=
  WP.mono (setStep_ok H F h.gg h.rsi (dmin_le ..)) fun u' ⟨p, g, R, hh, hs, _, hc⟩ => ⟨⟨p, (g _ (by decide)).trans h.rsi, hh, hs,
    h.lanes.congr fun r _ h₂ l hl => R r h₂ l hl, fun l hl => by
      rw [val_lo (dmin_dig l hl), ← h.vals l hl]
      exact vb_congr fun k hk => R _ (by omega_using [hk]) l hl⟩, hc⟩

end VG.Proof.SlhDsa.X86_64.WotsSha2.Ver
