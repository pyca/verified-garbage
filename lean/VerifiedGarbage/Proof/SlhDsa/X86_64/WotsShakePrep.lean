module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsShakeLoop
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Out
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx

-- separate module: the code around the steps of a pair of chain indices, apart from the steps' proof.

/-!
# SLH-DSA (SHAKE) on x86-64: before and after the steps of a pair of chain indices

`prep` establishes `SInv` at 0 steps (`prep_ok`), and `bound` moves the
captured values next to the ends of the chains and finds the last chain index
of the pair (`bound_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsShake

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (Params toByte WOTS_PRF)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsShake
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.SlhDsa.X86_64.Wots4
open VG.Proof.SlhDsa.X86_64.WotsSha2 (bytesAt_get wp_bswap wp_cmova frame_store)

variable {p : Params} {stk : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}
variable {hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed}

/-! ## The key pair addresses -/

theorem bswap_byte (x : BitVec 64) : ∀ j < 8, (bswap64 x).extractLsb' (8 * j) 8 = x.extractLsb' (8 * (7 - j)) 8 := by
  intro j hj
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bswap64
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;>
    iterate 8 (rcases i with _ | i; · simp)
  all_goals omega

/-- The bytes of the address's third word, reversed. -/
theorem kp_byte {x : Nat} (hx : x < 2 ^ 32) {j : Nat} (hj : j < 8) :
    (bswap64 (BitVec.ofNat 64 x)).extractLsb' (8 * j) 8 = if j < 4 then 0 else (toByte x 4).getD (j - 4) 0 := by
  rw [bswap_byte _ j hj]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.reduceLT, ite_true, ite_false, Spec.SlhDsa.toByte, List.range, List.range.loop,
      List.map, List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_ofNat, show BitVec.toNat (0 : Byte) = 0 from rfl]
  all_goals omega

theorem prepKps_ok (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) (H : Ok p stk) {u : State} (a : At S u)
    (h12 : u.gpr .r12 = BitVec.ofNat 64 kp) :
    WP isa (.block ((List.range 4).flatMap prepKp)) u fun u' => K [⟨at' S oKp, 32⟩] u u' ∧
      ∀ k < 4, ∀ j < 8, u'.mem (at' S (oKp + 8 * k + j)) = if j < 4 then 0 else (toByte (kp + k) 4).getD (j - 4) 0 := by
  have hkp := hE.kp_lt H.sz
  refine wp_range_flatMap (P := fun n u' => K [⟨at' S oKp, 32⟩] u u' ∧
      ∀ k < n, ∀ j < 8, u'.mem (at' S (oKp + 8 * k + j)) = if j < 4 then 0 else (toByte (kp + k) 4).getD (j - 4) 0) 4
    ⟨K.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩ fun n hn v ⟨kv, d⟩ => ?_
  unfold prepKp
  refine wp_mov fun v₁ w₁ => wp_addi fun v₂ w₂ => wp_bswap fun v₃ w₃ => ?_
  have k₃ : K [⟨at' S oKp, 32⟩] u v₃ := kv.trans (((K.upd _ w₁ (.inl rfl)).trans (K.upd _ w₂ (.inl rfl))).trans (K.upd _ w₃ (.inl rfl)))
  have m₃ : v₃.mem = v.mem := by rw [w₃.mem, w₂.mem, w₁.mem]
  have ax : v₃.gpr .rax = bswap64 (BitVec.ofNat 64 (kp + n)) := by
    rw [w₃.gpr, w₂.gpr, w₁.gpr, kv.gpr _ (by decide) (by decide), h12, sext_ofNat (by omega_using [hn]), ← BitVec.ofNat_add]
  refine wp_store (a := at' S (oKp + 8 * n)) (by rw [WotsSha2.at_off, (k₃.at a).rbx]) ((k₃.at a).wr (by unfold oKp; omega_using [hn])) fun v₄ w₄ => WP.block_nil ?_
  have f₄ : Frame [⟨at' S (oKp + 8 * n), 8⟩] v.mem v₄.mem := by rw [w₄.mem, m₃]; exact frame_store (n := 8) _ rfl
  refine ⟨k₃.trans ⟨fun g _ _ => by rw [w₄.gpr], w₄.rd, w₄.wr, ?_⟩, fun k hk j hj => ?_⟩
  · rw [m₃]
    refine f₄.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    rw [List.mem_singleton.mp hr, show at' S (oKp + 8 * n) = at' S oKp + BitVec.ofNat 64 (8 * n) from (Offset.add_add ..).symm]
    exact Offset.sub_base _ (by omega_using [hn])
  · by_cases e : k = n
    · subst e
      rw [w₄.mem, show at' S (oKp + 8 * k + j) = at' S (oKp + 8 * k) + BitVec.ofNat 64 j from (Offset.add_add ..).symm, writeW_byte _ _ _ (by omega_using [hj]) (by decide), ax]
      exact kp_byte (by omega_using [hkp, hn]) hj
    · rw [byte_keep f₄ (by omega_using [e, hj]) (by unfold oKp; omega_using [hn]) (by unfold oKp; omega_using [hk, hn, hj])]
      exact d k (by omega_using [hk, e]) j hj

/-! ## All before the steps -/

theorem prf_byte : ∀ j < 8, (BitVec.setWidth 64 (0x5000000 : BitVec 32)).extractLsb' (8 * j) 8 = if j < 4 then (toByte WOTS_PRF 4).getD j 0 else 0 := by
  decide +kernel

theorem zero_byte : ∀ j < 8, (BitVec.setWidth 64 (0 : BitVec 32)).extractLsb' (8 * j) 8 = if j < 4 then 0 else (toByte (0 - 1) 4).getD (j - 4) 0 := by
  decide +kernel

theorem prep_ok (H : Ok p stk) {c i : Nat} (hc : p.n = 8 * c) (hcw : nw (L p) = c) (c4 : c ≤ 4) {u : State} (hb : Base hE u)
    (h13 : u.gpr .r13 = BitVec.ofNat 64 i) : WP isa (.block (prep (L p))) u (SInv hE c i u.mem 0) := by
  have a : At S u := ⟨by
    have := hE.inScr (s := u) hb.wr (o := 0) (n := 65536) (by decide)
    rwa [show at' S 0 = S from BitVec.add_zero _] at this, hb.rbx⟩
  unfold prep
  rw [hcw, List.append_assoc]
  refine WP.block_append (WP.mono (prepKps_ok hE H a hb.r12) fun u₁ ⟨k₁, d₁⟩ => ?_)
  have a₁ := k₁.at a
  have F₁ : Frame (GR p S (σ.gpr .rsp)) u.mem u₁.mem := k₁.frame.sub fun r hr =>
    ⟨r, by rw [List.mem_singleton.mp hr]; exact mem_gr2 _ _, fun _ h => h⟩
  have b₁ : Base hE u₁ := base_gr H hb k₁.rd k₁.wr (fun r hr => k₁.gpr r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)) F₁
  have sk := (b₁.sk H.sz : bytesAt u₁.mem (at' S Layout.oSkSeed) p.n = skSeed)
  refine WP.block_append (WP.mono (wp_range_flatMap (P := fun n v => FI S (fun _ _ q => skSeed.getD q 0) u₁ (fun _ r => r < n) v) c
    ⟨K.refl _ _, fun _ _ _ _ x => absurd x (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ => rfl⟩ fun w hw v f => ?_) fun u₂ f₂ => ?_)
  · rw [oSkSeed_eq]
    refine wp_bcst (f.k.at a₁) (by omega_using [hw, c4]) fun v₁ q₁ m₁ _ r₁ => ?_
    rw [← List.append_nil (both w .xmm0)]
    refine (f.keep q₁ m₁).both a₁ (by omega_using [hw, c4]) (fun h hh k hk d hd => ?_) fun v₂ f₂ _ => WP.block_nil
      (f₂.congr fun h _ r _ => by constructor <;> intro x <;> omega_using [x])
    rw [r₁ k hk d hd, f.out (by omega_using []) (by omega_using [hw, c4, hd]), ← bytesAt_get sk (show 8 * w + d < p.n by omega_using [hw, hd, hc]),
      Offset.add_add, oSkSeed_eq, Nat.add_assoc]
  refine wp_mov32i fun u₃ w₃ => wp_mov32i fun u₄ w₄ => wp_mov32i fun u₅ w₅ => WP.block_nil ?_
  have g₅ : ∀ g, g ≠ .r9 → g ≠ .r10 → g ≠ .r14 → u₅.gpr g = u₂.gpr g := fun g h₁ h₂ h₃ => by rw [w₅.other g h₃, w₄.other g h₂, w₃.other g h₁]
  have m₅ : u₅.mem = u₂.mem := by rw [w₅.mem, w₄.mem, w₃.mem]
  have F₂ : Frame (GR p S (σ.gpr .rsp)) u₁.mem u₂.mem := f₂.k.frame.sub fun r hr =>
    ⟨r, by rw [List.mem_singleton.mp hr]; exact mem_gr1 _ _, fun _ h => h⟩
  refine ⟨base_gr H b₁ (by rw [w₅.rd, w₄.rd, w₃.rd, f₂.k.rd]) (by rw [w₅.wr, w₄.wr, w₃.wr, f₂.k.wr]) (fun r hr => ?_) (by rw [m₅]; exact F₂),
    ?_, w₅.gpr.trans (by decide), fun j hj => ?_, fun j hj => ?_, fun k hk j hj => ?_, fun h hh w hw k hk d hd => ?_,
    fun _ _ _ x => absurd x (Nat.not_lt_zero _), by rw [m₅]; exact F₁.trans F₂⟩
  · rw [g₅ r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide),
      f₂.k.gpr r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)]
  · rw [g₅ _ (by decide) (by decide) (by decide), f₂.k.gpr _ (by decide) (by decide), k₁.gpr _ (by decide) (by decide), h13]
  · rw [w₅.other _ (by decide), w₄.other _ (by decide), w₃.gpr]; exact prf_byte j hj
  · rw [w₅.other _ (by decide), w₄.gpr]; exact zero_byte j hj
  · rw [m₅, f₂.out (by unfold oKp; omega_using []) (by unfold oKp; omega_using [hk, hj])]; exact d₁ k hk j hj
  · rw [m₅, f₂.new h hh w (by omega_using [hw, c4]) hw k hk d hd]; rfl

/-! ## After the steps -/

/-- What the steps and `bound` leave in the states' memory: the ends of the
chains in the first rows of each half, and the captured values from row 8. -/
structure Rows (p : Params) (σ : State) (S : Addr) (kp : Nat) (pkSeed a16 skSeed : List Byte) (c i : Nat) (m : Mem) : Prop where
  vals : ∀ h < 2, ∀ w < c, ∀ k < 4, ∀ d < 8, m (at' S (oRow h w + 8 * k + d)) = (cv p skSeed pkSeed a16 kp k (i + h) 15).getD (8 * w + d) 0
  caps : ∀ h < 2, i + h < p.len → ∀ w < c, ∀ k < 4, ∀ d < 8, m (at' S (oRow h (8 + w) + 8 * k + d)) =
    (cv p skSeed pkSeed a16 kp k (i + h) (digitAt σ.mem S (i + h))).getD (8 * w + d) 0

theorem bound_ok (H : Ok p stk) {c i : Nat} (hcw : nw (L p) = c) (c4 : c ≤ 4) (hi : i < p.len) {m₀ : Mem} {u : State}
    (h : SInv hE c i m₀ 16 u) : WP isa (.block (bound (L p))) u fun u' => Base hE u' ∧ u'.gpr .r8 = S ∧ u'.gpr .r13 = BitVec.ofNat 64 i ∧
      u'.gpr .r10 = BitVec.ofNat 64 (min (i + 2) p.len) ∧ Frame (GR p S (σ.gpr .rsp)) m₀ u'.mem ∧ Rows p σ S kp pkSeed a16 skSeed c i u'.mem := by
  have hn := H.sz.n32
  have hl := H.sz.len
  have a : At S u := ⟨by
    have := hE.inScr (s := u) h.base.wr (o := 0) (n := 65536) (by decide)
    rwa [show at' S 0 = S from BitVec.add_zero _] at this, h.base.rbx⟩
  have hch : ∀ η < 2, ∀ w < c, c * η + w < 8 := fun η hη w hw => by
    rcases (by omega_using [hη] : η = 0 ∨ η = 1) with rfl | rfl <;> omega_using [hw, c4]
  have ho : ∀ x < 8, 3296 ≤ oC (p.n + 32) x ∧ oC (p.n + 32) x + 32 ≤ 3808 := fun x hx => by unfold oC; omega_using [hx, hn]
  let T := fun η k q => u.mem (at' S (oC (p.n + 32) (c * η + (q / 8 - 8)) + 8 * k + q % 8))
  unfold bound
  rw [hcw]
  refine WP.block_append (WP.mono (wp_range_flatMap (P := fun n v => FI S T u (fun η r => η < n ∧ 8 ≤ r ∧ r < 8 + c) v) 2
    ⟨K.refl _ _, fun _ _ _ _ x => absurd x.1 (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ => rfl⟩ fun η hη v f => ?_) fun u₁ f₁ => ?_)
  · refine WP.mono (wp_range_flatMap (P := fun n v => FI S T u (fun η' r => (η' < η ∧ 8 ≤ r ∧ r < 8 + c) ∨ (η' = η ∧ 8 ≤ r ∧ r < 8 + n)) v) c
      (f.congr fun η' _ r _ => ⟨fun x => by omega_using [x], Or.inl⟩) fun w hw v f => ?_)
      fun v f => f.congr fun η' _ r _ => by constructor <;> intro x <;> omega_using [x]
    have o := ho _ (hch η hη w hw)
    rw [oCap_eq hcw, show (L p).msgOff = p.n + 32 from rfl]
    refine wp_ld (f.k.at a) (by omega_using [o]) fun v₁ q₁ m₁ _ r₁ => ?_
    refine (f.keep q₁ m₁).sto a hη (by omega_using [hw, c4]) (fun k hk d hd => ?_) fun v₂ f₂ _ => WP.block_nil
      (f₂.congr fun η' _ r _ => by constructor <;> intro x <;> omega_using [x])
    rw [r₁ k hk d hd, f.out (by omega_using [o]) (by omega_using [o, hk, hd])]
    show _ = u.mem _
    rw [show (8 * (8 + w) + d) / 8 - 8 = w by omega_using [hd], show (8 * (8 + w) + d) % 8 = d by omega_using [hd]]
  refine wp_mov fun u₂ w₂ => wp_mov fun u₃ w₃ => wp_addi fun u₄ w₄ => wp_mov32i fun u₅ w₅ => wp_cmp fun u₆ g₆ m₆ rd₆ wr₆ _ cf₆ zf₆ =>
    wp_cmova cf₆ zf₆ fun u₇ w₇ => WP.block_nil ?_
  have m₇ : u₇.mem = u₁.mem := by rw [w₇.mem, m₆, w₅.mem, w₄.mem, w₃.mem, w₂.mem]
  have g₇ : ∀ g, g ≠ .r8 → g ≠ .r10 → g ≠ .rax → u₇.gpr g = u₁.gpr g := fun g h₁ h₂ h₃ => by
    rw [w₇.other g h₂, g₆, w₅.other g h₃, w₄.other g h₂, w₃.other g h₂, w₂.other g h₁]
  have F₁ : Frame (GR p S (σ.gpr .rsp)) u.mem u₁.mem := f₁.k.frame.sub fun r hr =>
    ⟨r, by rw [List.mem_singleton.mp hr]; exact mem_gr1 _ _, fun _ h => h⟩
  refine ⟨base_gr H h.base (by rw [w₇.rd, rd₆, w₅.rd, w₄.rd, w₃.rd, w₂.rd, f₁.k.rd]) (by rw [w₇.wr, wr₆, w₅.wr, w₄.wr, w₃.wr, w₂.wr, f₁.k.wr])
    (fun r hr => ?_) (by rw [m₇]; exact F₁), ?_, ?_, ?_, by rw [m₇]; exact h.frame.trans F₁, ⟨fun η hη w hw k hk d hd => ?_, fun η hη hlen w hw k hk d hd => ?_⟩⟩
  · rw [g₇ r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide),
      f₁.k.gpr r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)]
  · rw [w₇.other _ (by decide), g₆, w₅.other _ (by decide), w₄.other _ (by decide), w₃.other _ (by decide), w₂.gpr,
      f₁.k.gpr _ (by decide) (by decide), h.base.rbx]
  · rw [g₇ _ (by decide) (by decide) (by decide), f₁.k.gpr _ (by decide) (by decide), h.r13]
  · have e₁ : u₅.gpr .r10 = BitVec.ofNat 64 (i + 2) := by
      rw [w₅.other _ (by decide), w₄.gpr, w₃.gpr, w₂.other _ (by decide), f₁.k.gpr _ (by decide) (by decide), h.r13,
        show BitVec.signExtend 64 (2 : BitVec 32) = BitVec.ofNat 64 2 from by decide, ← BitVec.ofNat_add]
    have e₂ : u₅.gpr .rax = BitVec.ofNat 64 p.len := by rw [w₅.gpr]; exact zext_ofNat (show p.len < 2 ^ 32 by omega_using [hl, hn])
    rw [w₇.gpr, g₆, e₁, e₂, zf_eq (by omega_using [hi, hl, hn]) (by omega_using [hl, hn]), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_using [hi, hl, hn]), Nat.mod_eq_of_lt (by omega_using [hl, hn])]
    by_cases x : p.len < i + 2
    · rw [Nat.min_eq_right (Nat.le_of_lt x)]
      simp [show ¬ i + 2 < p.len by omega_using [x], show ¬ i + 2 = p.len by omega_using [x]]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt x)]
      by_cases x' : i + 2 = p.len
      · simp [x']
      · simp [show i + 2 < p.len by omega_using [x, x']]
  · rw [m₇, f₁.old η hη w (by omega_using [hw, c4]) (fun x => by omega_using [x, hw, c4]) k hk d hd, h.vals η hη w hw k hk d hd]; rfl
  · rw [m₇, f₁.new η hη (8 + w) (by omega_using [hw, c4]) ⟨hη, by omega_using [], by omega_using [hw]⟩ k hk d hd,
      ← h.caps η hη hlen (hE.dig _ hlen) w hw k hk d hd]
    show u.mem _ = _
    rw [show (8 * (8 + w) + d) / 8 - 8 = w by omega_using [hd], show (8 * (8 + w) + d) % 8 = d by omega_using [hd]]

end VG.Proof.SlhDsa.X86_64.WotsShake
