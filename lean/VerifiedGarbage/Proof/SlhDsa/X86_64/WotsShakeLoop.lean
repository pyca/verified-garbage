module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsShakeStep
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the loop of the steps, apart from the proofs of a step's parts.

/-!
# SLH-DSA (SHAKE) on x86-64: the 16 steps of a pair of chain indices

`SInv` is what holds after `t` steps: lane `k` of half `h` holds the value
that chain `i + h` of key pair `kp + k` has after `t - 1` applications of `F`,
and, once the steps have passed the chain's digit, the captured value.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsShake

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (Params toByte WOTS_PRF WOTS_HASH)
open VG.Spec.Sha3 (bytesAt shake256 keccakF)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsShake
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.Sha3 (byteOf)
open VG.Proof.SlhDsa (fld finalState shake256_getElem length_shake256)
open VG.Proof.SlhDsa.X86_64.Wots4
open VG.Proof.SlhDsa.X86_64.WotsSha2 (bytesAt_get)

variable {p : Params} {stk : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}
variable {hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed}

/-! ## What the chains' vector code changes -/

/-- The states, the row of the key pair addresses, the captured values and the call's return address. -/
abbrev GR (p : Params) (S sp : Addr) : List Region := [⟨S, 1600⟩, ⟨at' S 2368, 32⟩] ++ CRs S (p.n + 32) ++ [below sp 8]

theorem mem_gr1 (S sp : Addr) : (⟨S, 1600⟩ : Region) ∈ GR p S sp := List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
theorem mem_gr2 (S sp : Addr) : (⟨at' S 2368, 32⟩ : Region) ∈ GR p S sp :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
theorem mem_gr3 (S sp : Addr) {r : Region} (h : r ∈ CRs S (p.n + 32)) : r ∈ GR p S sp := List.mem_append_left _ (List.mem_append_right _ h)
theorem mem_gr4 (S sp : Addr) : below sp 8 ∈ GR p S sp := List.mem_append_right _ (List.mem_singleton_self _)

/-- What the code needs of the parameter set and the stack. -/
structure Ok (p : Params) (stk : Nat) : Prop where
  sz : Sz p
  shake : p.family = .shake
  stk8 : 8 ≤ stk
  stk24 : stk ≤ 24

theorem Ok.n (H : Ok p stk) : ∃ c, nw (L p) = c ∧ p.n = 8 * c ∧ 2 ≤ c ∧ c ≤ 4 := by
  have h₁ := H.sz.n16; have h₂ := H.sz.n32; have h₃ := H.sz.n8
  exact ⟨p.n / 8, rfl, by omega_using [h₃], by omega_using [h₁], by omega_using [h₂]⟩

theorem base_gr (H : Ok p stk) {s s' : State} (hb : Base hE s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hg : ∀ r, r ∈ [Reg.rsp, .rbp, .rbx, .r12, .r15] → s'.gpr r = s.gpr r) (hf : Frame (GR p S (σ.gpr .rsp)) s.mem s'.mem) : Base hE s' := by
  have hn := H.sz.n32
  refine hb.ofFrame hrd hwr hg hf (fun r hr => ?_) fun r hr => ?_ <;>
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr <;>
    rcases hr with ((rfl | rfl) | ⟨k, hk, rfl⟩) | rfl
  · exact ⟨_, by simp [wch], fun _ h => h⟩
  · exact ⟨_, by simp [wch], fun _ h => h⟩
  · exact ⟨_, tailA_mem k hk S sig kp _ stk, by
      have := sub_tailA (p := p) (S := S) (k := k) (a := p.n + 32) (l := 64) (by omega_using []) (by rw [strideA_eq]; omega_using [hn])
      rwa [laneA_eq] at this⟩
  · exact ⟨below (σ.gpr .rsp) stk, by simp [wch], below_sub H.stk8 (Nat.lt_of_le_of_lt H.stk24 (by decide))⟩
  · exact Offset.disjoint_base S (by decide) (by decide)
  · exact Entry.dscr (by decide) (by decide) (by decide)
  · exact Entry.dscr (by omega_using []) (by decide) (by omega_using [hk, hn])
  · exact ((hE.dstk (a := 2400) (m := 56) (by decide)).sub_left (below_sub H.stk8 (Nat.lt_of_le_of_lt H.stk24 (by decide)))).symm

/-- What the chains' vector code changes is not at `b`. -/
theorem gr_keep (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) (H : Ok p stk) {m m' : Mem} (hf : Frame (GR p S (σ.gpr .rsp)) m m')
    {b : Nat} (h : (1600 ≤ b ∧ b < 2368) ∨ (2400 ≤ b ∧ b < 3296) ∨ 3808 ≤ b ∨ ∃ k < 4, 3296 + 128 * k ≤ b ∧ b < 3296 + 128 * k + p.n + 32)
    (hb : b < 65536) : m' (at' S b) = m (at' S b) := by
  have hn := H.sz.n32
  have := hf.bytes (R := ⟨at' S b, 1⟩) (fun r hr => by
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl) | ⟨k, hk, rfl⟩) | rfl
    · exact Offset.disjoint_base S (by omega) (by omega_using [hb])
    · exact Entry.dscr (by omega) (by omega_using [hb]) (by decide)
    · exact Entry.dscr (by omega) (by omega_using [hb]) (by omega_using [hk, hn])
    · exact ((hE.dstk (a := b) (m := 1) (by omega_using [hb])).sub_left (below_sub H.stk8 (Nat.lt_of_le_of_lt H.stk24 (by decide)))).symm)
    (by show 1 ≤ 2 ^ 64; decide) (i := 0) (by show 0 < 1; decide)
  simpa using this

/-! ## The values -/

theorem cv_length (H : Ok p stk) (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) {k c t : Nat} (hk : k < 4) :
    (cv p skSeed pkSeed a16 kp k c t).length = p.n := by
  have h16 := a16_length hE.env
  have hpk := pk_length hE.env
  have hkp := hE.kp_lt H.sz
  have e : ∀ M d, ((famOf p).th pkSeed M d).length = d := by rw [famOf_shake H.shake]; exact fun M d => length_shake256 M d
  cases t with
  | zero => exact (congrArg _ (chainAt_zero H.sz h16 hpk (by omega_using [hkp, hk]) c)).trans (e _ _)
  | succ t => exact (congrArg _ (chainAt_succ H.sz h16 hpk (kp + k) c t)).trans (e _ _)

theorem sk_length (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) : skSeed.length = p.n := by
  have h : bytesAt σ.mem (at' S Layout.oSkSeed) p.n = skSeed := hE.sk
  rw [← h, bytesAt_length']

/-- The value that step `t` hashes. -/
def pv (p : Params) (skSeed pkSeed a16 : List Byte) (kp i t : Nat) (h k : Nat) : List Byte :=
  if t = 0 then skSeed else cv p skSeed pkSeed a16 kp k (i + h) (t - 1)

/-- The value after step `t`. -/
theorem cv_step (H : Ok p stk) (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) {i h k t : Nat} (hk : k < 4) :
    cv p skSeed pkSeed a16 kp k (i + h) t =
      shake256 (pkSeed ++ fld a16 (if t = 0 then WOTS_PRF else WOTS_HASH) (kp + k) (i + h) (t - 1) ++ pv p skSeed pkSeed a16 kp i t h k) p.n := by
  have h16 := a16_length hE.env
  have hpk := pk_length hE.env
  have hkp := hE.kp_lt H.sz
  have e : ∀ M d, (famOf p).th pkSeed M d = shake256 M d := by rw [famOf_shake H.shake]; exact fun M d => rfl
  cases t with
  | zero => exact (chainAt_zero H.sz h16 hpk (by omega_using [hkp, hk]) _).trans (e _ _)
  | succ t => exact (chainAt_succ H.sz h16 hpk (kp + k) _ t).trans (e _ _)

/-- After `t` steps of the chains `i` and `i + 1`, from the memory `m₀`. -/
structure SInv (hE : Entry p stk σ S sig kp idx pkSeed a16 skSeed) (c i : Nat) (m₀ : Mem) (t : Nat) (u : State) : Prop where
  base : Base hE u
  r13 : u.gpr .r13 = BitVec.ofNat 64 i
  r14 : u.gpr .r14 = BitVec.ofNat 64 t
  r9 : ∀ j < 8, (u.gpr .r9).extractLsb' (8 * j) 8 = if j < 4 then (toByte (if t = 0 then WOTS_PRF else WOTS_HASH) 4).getD j 0 else 0
  r10 : ∀ j < 8, (u.gpr .r10).extractLsb' (8 * j) 8 = if j < 4 then 0 else (toByte (t - 1) 4).getD (j - 4) 0
  kps : ∀ k < 4, ∀ j < 8, u.mem (at' S (oKp + 8 * k + j)) = if j < 4 then 0 else (toByte (kp + k) 4).getD (j - 4) 0
  vals : ∀ h < 2, ∀ w < c, ∀ k < 4, ∀ d < 8, u.mem (at' S (oRow h w + 8 * k + d)) = (pv p skSeed pkSeed a16 kp i t h k).getD (8 * w + d) 0
  caps : ∀ h < 2, i + h < p.len → digitAt σ.mem S (i + h) < t → ∀ w < c, ∀ k < 4, ∀ d < 8,
    u.mem (at' S (oC (p.n + 32) (c * h + w) + 8 * k + d)) =
      (cv p skSeed pkSeed a16 kp k (i + h) (digitAt σ.mem S (i + h))).getD (8 * w + d) 0
  frame : Frame (GR p S (σ.gpr .rsp)) m₀ u.mem

theorem SInv.fp (H : Ok p stk) {c i t : Nat} (hc : p.n = 8 * c) (c2 : 2 ≤ c) (c4 : c ≤ 4) (hi : i < p.len) {m₀ : Mem} {u : State}
    (h : SInv hE c i m₀ t u) : FP S c pkSeed a16 (if t = 0 then WOTS_PRF else WOTS_HASH) kp i (t - 1) (pv p skSeed pkSeed a16 kp i t) u := by
  have env := h.base.env H.sz
  have hl := H.sz.len
  refine ⟨⟨?_, h.base.rbx⟩, c2, c4, (pk_length hE.env).trans hc,
    a16_length hE.env, fun h k hk => ?_, fun j hj => ?_, h.r9, h.r10, h.r13, by omega_using [hi, hl, hc, c4], h.kps, h.vals⟩
  · have := hE.inScr (s := u) h.base.wr (o := 0) (n := 65536) (by decide)
    rwa [show at' S 0 = S from BitVec.add_zero _] at this
  · unfold pv
    by_cases x : t = 0
    · rw [ite_eq_left x, ← hc]; exact sk_length hE
    · rw [ite_eq_right x, ← hc]; exact cv_length H hE hk
  · by_cases x : j < 8 * c
    · rw [ite_eq_left x, ← bytesAt_get (env.seedA 0 (by decide)) (show j < p.n by omega_using [x, hc]), Offset.add_add, laneA_eq]
    · rw [ite_eq_right x, ← bytesAt_get (env.adrsA 0 (by decide)) (show j - 8 * c < 16 by omega_using [hj, x]), Offset.add_add, laneA_eq]
      rw [show 3296 + 128 * 0 + p.n + (j - 8 * c) = 3296 + j by omega_using [x, hc]]

/-! ## A step -/

theorem hash_byte : ∀ t < 16, ∀ j < 8, (BitVec.ofNat 64 t <<< 56).extractLsb' (8 * j) 8 = if j < 4 then 0 else (toByte t 4).getD (j - 4) 0 := by
  decide +kernel

theorem type_byte : ∀ j < 8, (BitVec.setWidth 64 (0 : BitVec 32)).extractLsb' (8 * j) 8 = if j < 4 then (toByte WOTS_HASH 4).getD j 0 else 0 := by
  decide +kernel

/-- The scalar end of a step. -/
theorem next_ok {t : Nat} {u : State} (hr : u.gpr .r14 = BitVec.ofNat 64 t) (ht : t < 16) :
    WP isa (.block next) u fun u' => u'.gpr .r9 = BitVec.setWidth 64 (0 : BitVec 32) ∧ u'.gpr .r10 = BitVec.ofNat 64 t <<< 56 ∧
      u'.gpr .r14 = BitVec.ofNat 64 (t + 1) ∧ (∀ g, g ≠ .r9 → g ≠ .r10 → g ≠ .r14 → u'.gpr g = u.gpr g) ∧ u'.mem = u.mem ∧ u'.rd = u.rd ∧
      u'.wr = u.wr ∧ u'.zf = some (decide (t + 1 = 16)) := by
  refine wp_mov32i fun u₁ w₁ => wp_mov fun u₂ w₂ => wp_shl (by decide) (by decide) fun u₃ w₃ => wp_addi fun u₄ w₄ =>
    wp_cmpi fun u₅ g₅ m₅ rd₅ wr₅ zf₅ => WP.block_nil ?_
  have h14 : u₄.gpr .r14 = BitVec.ofNat 64 (t + 1) := by
    rw [w₄.gpr, w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide), hr,
      show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 from by decide, ← BitVec.ofNat_add]
  refine ⟨?_, ?_, by rw [g₅, h14], fun g h₁ h₂ h₃ => by rw [g₅, w₄.other g h₃, w₃.other g h₂, w₂.other g h₂, w₁.other g h₁],
    by rw [m₅, w₄.mem, w₃.mem, w₂.mem, w₁.mem], by rw [rd₅, w₄.rd, w₃.rd, w₂.rd, w₁.rd], by rw [wr₅, w₄.wr, w₃.wr, w₂.wr, w₁.wr], ?_⟩
  · rw [g₅, w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide), w₁.gpr]
  · rw [g₅, w₄.other _ (by decide), w₃.gpr, w₂.gpr, w₁.other _ (by decide), hr]
  · rw [zf₅, h14, show BitVec.signExtend 64 (16 : BitVec 32) = BitVec.ofNat 64 16 from by decide, zf_eq (by omega_using [ht]) (by decide)]

/-- The capture of both halves. -/
theorem captures_ok {Λ : Layout} {c i t : Nat} {u : State} (hc : nw Λ = c) (c4 : c ≤ 4) (hm : Λ.msgOff ≤ 64) (a : At S u)
    (h13 : u.gpr .r13 = BitVec.ofNat 64 i) (h14 : u.gpr .r14 = BitVec.ofNat 64 t) (hi : i ≤ 100) (ht : t < 16) :
    WP isa (.block (capture Λ 0 ++ capture Λ 1)) u fun u' => K (CRs S Λ.msgOff) u u' ∧ ∀ h < 2, ∀ w < c, ∀ k < 4, ∀ d < 8,
      u'.mem (at' S (oC Λ.msgOff (c * h + w) + 8 * k + d)) = if u.mem (at' S (Layout.oDigits + (i + h))) = BitVec.ofNat 8 t then
        u.mem (at' S (oRow h w + 8 * k + d)) else u.mem (at' S (oC Λ.msgOff (c * h + w) + 8 * k + d)) := by
  refine WP.block_append (WP.mono (capture_ok hc c4 hm (h := 0) (by decide) a h13 h14 hi ht) fun u₁ ⟨k₁, c₁⟩ => ?_)
  refine WP.mono (capture_ok hc c4 hm (h := 1) (by decide) (k₁.at a) ((k₁.gpr _ (by decide) (by decide)).trans h13)
    ((k₁.gpr _ (by decide) (by decide)).trans h14) hi ht) fun u₂ ⟨k₂, c₂⟩ => ⟨k₁.trans k₂, fun h hh w hw k hk d hd => ?_⟩
  rcases (by omega_using [hh] : h = 0 ∨ h = 1) with rfl | rfl
  · rw [c₂ _ (by omega_using [hw, c4]) k hk d hd, ite_eq_right (fun q => by have := q.1; omega_using [this, hw]), c₁ _ (by omega_using [hw, c4]) k hk d hd,
      show c * 0 + w - c * 0 = w by omega_using []]
    exact ite_congr (propext ⟨fun q => q.2, fun q => ⟨by omega_using [hw], q⟩⟩) (fun _ => rfl) fun _ => rfl
  · rw [c₂ _ (by omega_using [hw, c4]) k hk d hd, c₁ _ (by omega_using [hw, c4]) k hk d hd,
      ite_eq_right (c := (c * 0 ≤ c * 1 + w ∧ c * 1 + w < c * 0 + c) ∧ _) (fun q => by have := q.1; omega_using [this]), show c * 1 + w - c * 1 = w by omega_using [],
      cr_keep k₁.frame hm (Or.inr (by rw [oDigits_eq]; omega_using [])) (by rw [oDigits_eq]; omega_using [hi]),
      cr_keep k₁.frame hm (Or.inl (by have := oRow_le (h := 1) (r := w) (by decide) (by omega_using [hw, c4]); omega_using [this, hk, hd]))
        (by have := oRow_le (h := 1) (r := w) (by decide) (by omega_using [hw, c4]); omega_using [this, hk, hd])]
    exact ite_congr (propext ⟨fun q => q.2, fun q => ⟨by omega_using [hw], q⟩⟩) (fun _ => rfl) fun _ => rfl

/-- Step `t` of the chains: `PRF` if `t` is 0, and else `F`. -/
theorem step_ok (H : Ok p stk) {c i t : Nat} (hc : p.n = 8 * c) (hcw : nw (L p) = c) (c2 : 2 ≤ c) (c4 : c ≤ 4) (hi : i < p.len) (ht : t < 16)
    {m₀ : Mem} {u : State} (h : SInv hE c i m₀ t u) :
    WP isa (step (L p)) u fun u' => SInv hE c i m₀ (t + 1) u' ∧ u'.zf = some (decide (t + 1 = 16)) := by
  have F := h.fp H hc c2 c4 hi
  have hl := H.sz.len
  have hm : (L p).msgOff ≤ 64 := by show p.n + 32 ≤ 64; have := H.sz.n32; omega_using [this]
  have i100 : i ≤ 100 := by omega_using [hi, hl, hc, c4]
  unfold step
  refine WP.seq (WP.block_append (WP.mono (fill_ok F hcw) fun u₁ ⟨k₁, b₁⟩ => ?_))
  have a₁ := k₁.at F.at_
  refine permArgs_ok a₁.rbx fun u₂ di₂ si₂ g₂ m₂ rd₂ wr₂ => ?_
  have sp₂ : u₂.gpr .rsp = σ.gpr .rsp := by rw [g₂ _ (by decide) (by decide), k₁.gpr _ (by decide) (by decide), h.base.rsp]
  have dst : (below (u₂.gpr .rsp) 8).Disjoint ⟨S, 65536⟩ := by
    rw [sp₂]
    have := (hE.dstk (a := 0) (m := 65536) (by decide)).sub_left (below_sub (sp := σ.gpr .rsp) H.stk8 (Nat.lt_of_le_of_lt H.stk24 (by decide)))
    rwa [show at' S 0 = S from BitVec.add_zero _] at this
  let M := fun h k => pkSeed ++ fld a16 (if t = 0 then WOTS_PRF else WOTS_HASH) (kp + k) (i + h) (t - 1) ++ pv p skSeed pkSeed a16 kp i t h k
  have hM : ∀ h, ∀ k < 4, (M h k).length = 16 * c + 32 := fun h k hk => F.len h hk
  refine WP.seq (WP.mono (perm_ok (A := fun h k => start (M h k)) (by rw [wr₂]; exact a₁.scr) di₂ si₂ dst fun h hh k hk q hq => by
    rw [m₂, b₁ h hh k hk q hq]
    exact (start_byte (by rw [hM h k hk]; omega_using []) (by rw [hM h k hk]; omega_using [c4]) hq).symm) fun u₃ ⟨b₃, g₃, rd₃, wr₃, f₃⟩ => ?_)
  rw [sp₂] at f₃
  have g₁₃ : ∀ g, g ∈ [Reg.rsp, .rbp, .rbx, .r12, .r13, .r14, .r15] → u₃.gpr g = u.gpr g := fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rw [g₃ g (by rintro rfl; revert hg; decide) (by rintro rfl; revert hg; decide), g₂ g (by rintro rfl; revert hg; decide) (by rintro rfl; revert hg; decide),
      k₁.gpr g (by rintro rfl; revert hg; decide) (by rintro rfl; revert hg; decide)]
  have F₃ : Frame (GR p S (σ.gpr .rsp)) u.mem u₃.mem := by
    have x : Frame (GR p S (σ.gpr .rsp)) u.mem u₁.mem := k₁.frame.sub fun r hr =>
      ⟨r, by rw [List.mem_singleton.mp hr]; exact mem_gr1 _ _, fun _ h => h⟩
    have y : Frame (GR p S (σ.gpr .rsp)) u₂.mem u₃.mem := f₃.sub fun r hr => ⟨r, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact mem_gr1 _ _
      · exact mem_gr4 _ _, fun _ h => h⟩
    rw [m₂] at y
    exact x.trans y
  have B₃ : Base hE u₃ := base_gr H h.base (by rw [rd₃, rd₂, k₁.rd]) (by rw [wr₃, wr₂, k₁.wr]) (fun r hr => g₁₃ r (by revert r; decide)) F₃
  have a₃ : At S u₃ := ⟨by rw [wr₃, wr₂]; exact a₁.scr, B₃.rbx⟩
  -- The new values.
  have new : ∀ h < 2, ∀ w < c, ∀ k < 4, ∀ d < 8, u₃.mem (at' S (oRow h w + 8 * k + d)) = (cv p skSeed pkSeed a16 kp k (i + h) t).getD (8 * w + d) 0 :=
    fun h hh w hw k hk d hd => by
      have hq : 8 * w + d < p.n := by omega_using [hw, hd, hc]
      have := b₃ h hh k hk (8 * w + d) (by omega_using [hw, hd, c4])
      rw [show (8 * w + d) / 8 = w by omega_using [hd], show (8 * w + d) % 8 = d by omega_using [hd]] at this
      rw [this, cv_step H hE hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_shake256]; exact hq), Option.getD_some,
        shake256_getElem _ hq (by omega_using [hw, hd, c4])]
      rfl
  have fS : ∀ b, 1600 ≤ b → b < 65536 → u₃.mem (at' S b) = u.mem (at' S b) := fun b h₁ h₂ => by
    have fS : Frame [⟨S, 1600⟩, below (σ.gpr .rsp) 8] u.mem u₃.mem :=
      (k₁.frame.sub fun r hr => ⟨r, by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self .., fun _ h => h⟩).trans (by rw [← m₂]; exact f₃)
    have := fS.bytes (R := ⟨at' S b, 1⟩) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint_base S h₁ (by omega_using [h₂])
      · rw [← sp₂]; exact (dst.sub_right (Offset.sub_base _ (by omega_using [h₂]))).symm) (by show 1 ≤ 2 ^ 64; decide) (i := 0)
      (by show 0 < 1; decide)
    simpa using this
  refine WP.block_append (WP.mono (captures_ok hcw c4 hm a₃ ((g₁₃ _ (by decide)).trans h.r13) ((g₁₃ _ (by decide)).trans h.r14) i100 ht) fun u₄ ⟨k₄, c₄⟩ => ?_)
  have F₄ : Frame (GR p S (σ.gpr .rsp)) u₃.mem u₄.mem := k₄.frame.sub fun r hr =>
    ⟨r, mem_gr3 _ _ hr, fun _ h => h⟩
  refine WP.mono (next_ok ((k₄.gpr _ (by decide) (by decide)).trans ((g₁₃ _ (by decide)).trans h.r14)) ht) fun u₅ ⟨r9₅, r10₅, r14₅, g₅, m₅, rd₅, wr₅, zf₅⟩ =>
    ⟨⟨?_, ?_, r14₅, fun j hj => ?_, fun j hj => ?_, fun k hk j hj => ?_, fun h' hh w hw k hk d hd => ?_, fun h' hh hlen hdig w hw k hk d hd => ?_, ?_⟩, zf₅⟩
  · refine base_gr H B₃ (by rw [rd₅, k₄.rd]) (by rw [wr₅, k₄.wr]) (fun r hr => ?_) (by rw [m₅]; exact F₄)
    rw [g₅ r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide),
      k₄.gpr r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)]
  · rw [g₅ _ (by decide) (by decide) (by decide), k₄.gpr _ (by decide) (by decide), g₁₃ _ (by decide)]; exact h.r13
  · rw [r9₅]; exact type_byte j hj
  · rw [r10₅]; exact hash_byte t ht j hj
  · rw [m₅, cr_keep k₄.frame hm (Or.inl (by unfold oKp; omega_using [hk, hj])) (by unfold oKp; omega_using [hk, hj]), ← h.kps k hk j hj]
    exact fS _ (by unfold oKp; omega_using []) (by unfold oKp; omega_using [hk, hj])
  · have := oRow_le hh (show w < 25 by omega_using [hw, c4])
    rw [m₅, cr_keep k₄.frame hm (Or.inl (by omega_using [this, hk, hd])) (by omega_using [this, hk, hd]), new h' hh w hw k hk d hd]
    rfl
  · have e : u₃.mem (at' S (Layout.oDigits + (i + h'))) = σ.mem (at' S (Layout.oDigits + (i + h'))) := B₃.digit H.sz hlen
    rw [m₅, show p.n + 32 = (L p).msgOff from rfl, c₄ h' hh w hw k hk d hd, e]
    by_cases x : digitAt σ.mem S (i + h') = t
    · rw [ite_eq_left (by rw [← x, digitAt, BitVec.ofNat_toNat, BitVec.setWidth_eq]), new h' hh w hw k hk d hd, x]
    · rw [ite_eq_right (fun q => x (by rw [digitAt, q, BitVec.toNat_ofNat]; omega_using [ht])), ← h.caps h' hh hlen (by omega_using [x, hdig]) w hw k hk d hd]
      exact fS _ (by unfold oC; omega_using []) (by unfold oC; have := H.sz.n32; have e₂ : (L p).msgOff = p.n + 32 := rfl; rcases (by omega_using [hh] : h' = 0 ∨ h' = 1) with rfl | rfl <;> omega_using [this, e₂, hw, c4, hk, hd])
  · rw [m₅]; exact (h.frame.trans F₃).trans F₄

/-- The 16 steps. -/
theorem steps_ok (H : Ok p stk) {c i : Nat} (hc : p.n = 8 * c) (hcw : nw (L p) = c) (c2 : 2 ≤ c) (c4 : c ≤ 4) (hi : i < p.len) {m₀ : Mem}
    {u : State} (h : SInv hE c i m₀ 0 u) : WP isa (.loop (step (L p)) .ne) u (SInv hE c i m₀ 16) := by
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ 16 ∧ SInv hE c i m₀ (16 - n) u)
    (fun n u hu => ?_) 16 u ⟨by decide, Nat.le_refl _, h⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  refine WP.mono (step_ok H hc hcw c2 c4 hi (by omega_using [h₁, h₂]) hu) fun u' ⟨hu', hzf⟩ => ?_
  by_cases e : 16 - n + 1 = 16
  · rw [e] at hu'
    exact Or.inl ⟨by rw [eval_ne hzf, decide_eq_true e]; rfl, hu'⟩
  · refine Or.inr ⟨by rw [eval_ne hzf, decide_eq_false e]; rfl, n - 1, by omega_using [h₁],
      ⟨by omega_using [e, h₁, h₂], by omega_using [h₂], ?_⟩⟩
    rw [show 16 - (n - 1) = 16 - n + 1 by omega_using [h₁, h₂, e]]; exact hu'

end VG.Proof.SlhDsa.X86_64.WotsShake
