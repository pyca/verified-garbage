module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignCall
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlKem.Mem

-- separate module: the prologue's copies, checked by the taint analysis, built in parallel with the sponge's calls

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `sign`: the prologue

Untrusted: everything here is checked by Lean. `signPro`: `scratch` to
`ebx`, the four keys of `sk` to `oKeys` (`keys_ok`), `PK.seed` to every
lane (`seeds_ok`), and the two bytes `0 ‖ ctx_len` to `oHdr` (`hdr_ok`),
from the state after the leaf's push to one where `Ctx` holds (`pro_ok`,
`pro_piece`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR P0_esp P0_wr Only)
open VG.Impl.SlhDsa.X86 (Layout copyWords)
open VG.Impl.SlhDsa.X86.Shake (signPro seedLanes)

section
variable {p : Params} {stack : Nat} {s₀ : State}

/-! ## The leaf's push -/

theorem p0_frame (he : Ent p stack s₀) : Frame [frameR s₀] s₀.mem (P0 s₀).mem := by
  have hf := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide)
    (by show 16 ≤ _; have := he.pre.sp; have := he.st; omega_arith)
  exact hf

/-- Bytes apart from the stack the contract gives, after the push. -/
theorem p0_bytes (he : Ent p stack s₀) {a : Addr} {n : Nat} (hk : (sStk s₀ stack).Disjoint ⟨a, n⟩)
    (hn : n ≤ 2 ^ 64) : bytesAt (P0 s₀).mem a n = bytesAt s₀.mem a n :=
  bytesAt_frame (p0_frame he) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (hk.sub_left he.frame_sub).symm) hn

/-- The arguments, after the push. -/
theorem p0_arg (he : Ent p stack s₀) {i : Nat} (hi : i < 8) : (P0 s₀).mem.readW (argAddr s₀ i) 32 = arg s₀ i := by
  rw [readW_frame (p0_frame he) fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ((he.pre.kArgs.sub_left he.frame_sub).sub_right (Ent.sub_of_contains (he.arg_in hi))).symm]
  rfl

theorem scr_addr (he : Ent p stack s₀) {o : Nat} (ho : o < scrLen) : addr (arg s₀ 7) o = at' (SA s₀) o :=
  scr_ea he ho

/-- A part of `scratch` is writable in the body. -/
theorem scr_in {t : State} (he : Ent p stack s₀) (hw : t.wr = frameR s₀ :: s₀.wr) {o l : Nat}
    (hl : o + l ≤ scrLen) : InRegions t.wr (at' (SA s₀) o) l :=
  ⟨SC s₀, by rw [hw, he.pre.wr]; simp, Offset.contains_base _ hl (by have : scrLen = 65536 := rfl; omega_arith)⟩

theorem scr_in' {t : State} (he : Ent p stack s₀) (hw : t.wr = frameR s₀ :: s₀.wr) {o l : Nat}
    (hl : o + l ≤ scrLen) : InRegions (t.rd ++ t.wr) (at' (SA s₀) o) l := by
  obtain ⟨r, hr, h⟩ := scr_in he hw hl
  exact ⟨r, List.mem_append_right _ hr, h⟩

/-! ## The keys -/

/-- Where `sk` is. -/
abbrev SKA (s₀ : State) : Addr := (arg s₀ 0).setWidth 64

theorem chunk_bytesAt (m : Mem) (a : Addr) {n c L : Nat} (h : n * c + n ≤ L) :
    chunk (bytesAt m a L) n c = bytesAt m (a + BitVec.ofNat 64 (n * c)) n := by
  refine List.ext_getElem ?_ fun k h₁ h₂ => ?_
  · simp only [chunk, bytesAt, List.length_take, List.length_drop, List.length_map, List.length_range]
    omega_arith
  simp only [chunk, bytesAt, List.length_take, List.length_drop, List.length_map, List.length_range] at h₁
  simp [chunk, bytesAt, BitVec.add_assoc, BitVec.ofNat_add]

/-- What the copies keep. -/
structure Regs (s s' : State) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr

theorem Regs.trans {s₁ s₂ s₃ : State} (h₁ : Regs s₁ s₂) (h₂ : Regs s₂ s₃) : Regs s₁ s₃ :=
  ⟨fun r h => by rw [h₂.gpr r h, h₁.gpr r h], by rw [h₂.rd, h₁.rd], by rw [h₂.wr, h₁.wr]⟩

theorem keyR_sub {c : Nat} (hc : c < 4) {n : Nat} (hn : n ≤ 32) {S : Addr} :
    Region.Sub ⟨at' S (Layout.oKeys + 32 * c), n⟩ ⟨at' S Layout.oKeys, 128⟩ :=
  Offset.sub _ (by omega_arith) (by omega_arith)

/-- The keys' copies, `c` of them. -/
theorem keys_ok (hP : PF p) (he : Ent p stack s₀) {s₁ : State} (hb : s₁.gpr .ebx = arg s₀ 7)
    (hs : s₁.gpr .esi = arg s₀ 0) (hrd : s₁.rd = s₀.rd) (hwr : s₁.wr = frameR s₀ :: s₀.wr) :
    ∀ c ≤ 4, WP isa (.block ((List.range c).flatMap fun c =>
      copyWords .ebx (Layout.oKeys + 32 * c) .esi (p.n * c) (p.n / 4))) s₁ fun s => Regs s₁ s ∧
        Frame [⟨at' (SA s₀) Layout.oKeys, 128⟩] s₁.mem s.mem ∧
        ∀ c' < c, bytesAt s.mem (at' (SA s₀) (Layout.oKeys + 32 * c')) p.n =
          bytesAt s₁.mem (SKA s₀ + BitVec.ofNat 64 (p.n * c')) p.n := by
  have hn := hP.n32
  have hn4 := hP.n4
  have h4 : 4 * (p.n / 4) = p.n := by omega_arith
  have dSk : (SC s₀).Disjoint ⟨SKA s₀, p.skLen⟩ := he.pre.skScr.symm
  have nSk := he.pre.nSk
  have hsk : p.skLen = 4 * p.n := rfl
  intro c₀ hc₀
  refine wp_range_flatMap (M := isa) (fun c s => Regs s₁ s ∧ Frame [⟨at' (SA s₀) Layout.oKeys, 128⟩] s₁.mem s.mem ∧
      ∀ c' < c, bytesAt s.mem (at' (SA s₀) (Layout.oKeys + 32 * c')) p.n =
        bytesAt s₁.mem (SKA s₀ + BitVec.ofNat 64 (p.n * c')) p.n) (fun c s hc ⟨rg, fr, hk⟩ => ?_) c₀ hc₀ s₁
    ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain hnc : p.n * c + p.n ≤ 4 * p.n := by
    have := Nat.mul_le_mul_left p.n (show c ≤ 3 by omega_arith); omega_arith
  have : Layout.oKeys = 3168 := rfl
  refine (copyWords_ok (t := .ebx) (src := .esi) (by decide) (by decide) (s := s)
    (D := at' (SA s₀) (Layout.oKeys + 32 * c)) (S := SKA s₀ + BitVec.ofNat 64 (p.n * c)) (w := p.n / 4)
    (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) ?_ (by omega_arith)).mono
    fun s' cp => ?_
  · rw [rg.gpr _ (by decide), hb, scr_addr he (by simp only [Layout.oKeys]; have : scrLen = 65536 := rfl; omega_arith),
      at_add, at_add, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · rw [rg.gpr _ (by decide), hs, addr, Proof.MlKem.X86.ea_off (by rw [hsk] at nSk; omega_arith), BitVec.add_assoc,
      BitVec.ofNat_add_ofNat]
  · rw [rg.wr, ← at_add]; exact scr_in he hwr (by simp only [Layout.oKeys]; have : scrLen = 65536 := rfl; omega_arith)
  · refine ⟨⟨SKA s₀, p.skLen⟩, by rw [rg.rd, rg.wr, hrd, he.pre.rd]; simp, ?_⟩
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact Offset.contains_base _ (by rw [hsk]; omega_arith) (by omega_arith)
  · rw [h4]
    exact (dSk.sub_left (Ent.scr_sub (by simp only [Layout.oKeys]; have : scrLen = 65536 := rfl; omega_arith))).sub_right
      (Offset.sub_base _ (by rw [hsk]; omega_arith))
  · rw [h4] at cp
    have fr' : Frame [⟨at' (SA s₀) Layout.oKeys, 128⟩] s.mem s'.mem :=
      cp.frame.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, keyR_sub hc hn⟩
    have hskb : bytesAt s.mem (SKA s₀ + BitVec.ofNat 64 (p.n * c)) p.n =
        bytesAt s₁.mem (SKA s₀ + BitVec.ofNat 64 (p.n * c)) p.n :=
      bytesAt_frame fr (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (dSk.sub_left (Ent.scr_sub (by decide))).sub_right (Offset.sub_base _ (by rw [hsk]; omega_arith)) |>.symm)
        (by omega_arith)
    refine ⟨rg.trans ⟨cp.gpr, cp.rd, cp.wr⟩, fr.trans fr', fun c' hc' => ?_⟩
    by_cases e : c' = c
    · subst e; rw [cp.bytes, hskb]
    · rw [bytesAt_frame cp.frame (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint _ (by omega_arith) (by omega_arith) (by omega_arith)) (by omega_arith)]
      exact hk c' (by omega_arith)

/-- A copy of `n` bytes within `scratch`. -/
theorem copyS_ok (hP : PF p) (he : Ent p stack s₀) {s : State} (hb : s.gpr .ebx = arg s₀ 7)
    (hwr : s.wr = frameR s₀ :: s₀.wr) {o₁ o₂ : Nat} (h₁ : o₁ + p.n ≤ scrLen) (h₂ : o₂ + p.n ≤ scrLen)
    (hd : o₂ + p.n ≤ o₁ ∨ o₁ + p.n ≤ o₂) :
    WP isa (.block (copyWords .ebx o₂ .ebx o₁ (p.n / 4))) s fun s' =>
      CopyPost s s' (at' (SA s₀) o₂) (at' (SA s₀) o₁) p.n := by
  have hn := hP.n32
  have hn4 := hP.n4
  have h4 : 4 * (p.n / 4) = p.n := by omega_arith
  have hs : scrLen = 65536 := rfl
  refine (copyWords_ok (t := .ebx) (src := .ebx) (by decide) (by decide) (s := s)
    (D := at' (SA s₀) o₂) (S := at' (SA s₀) o₁) (w := p.n / 4)
    (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) ?_ (by omega_arith)).mono
    fun s' cp => by rw [h4] at cp; exact cp
  · rw [hb, scr_addr he (by omega_arith), at_add]
  · rw [hb, scr_addr he (by omega_arith), at_add]
  · rw [← at_add]; exact scr_in he hwr (by omega_arith)
  · rw [← at_add]; refine ⟨SC s₀, List.mem_append_right _ (by rw [hwr, he.pre.wr]; simp), ?_⟩
    exact Offset.contains_base _ (by omega_arith) (by omega_arith)
  · rw [h4]; exact Offset.disjoint _ hd (by omega_arith) (by omega_arith)

set_option linter.unusedSimpArgs false in
theorem laneA_sub {k : Nat} (hk : k < 4) {n : Nat} (hn : n ≤ 32) {S : Addr} :
    Region.Sub ⟨at' S (Layout.laneA k), n⟩ ⟨at' S Layout.oA, Layout.oN - Layout.oA⟩ :=
  Offset.sub _ (by simp only [Layout.laneA]; omega_arith)
    (by simp only [Layout.laneA, Layout.oA, Layout.oN, Layout.strideA, Layout.nodeSlots]; omega_arith)
set_option linter.unusedSimpArgs false in
theorem laneB_sub {k : Nat} (hk : k < 4) {n : Nat} (hn : n ≤ 32) {S : Addr} :
    Region.Sub ⟨at' S (Layout.laneB k), n⟩ ⟨at' S Layout.oA, Layout.oN - Layout.oA⟩ :=
  Offset.sub _ (by simp only [Layout.laneB, Layout.oA, Layout.oB]; omega_arith)
    (by simp only [Layout.laneB, Layout.oA, Layout.oB, Layout.oN, Layout.strideB, Layout.nodeSlots]; omega_arith)

set_option linter.unusedSimpArgs false in
/-- `PK.seed` to every lane. -/
theorem seeds_ok (hP : PF p) (he : Ent p stack s₀) {s₂ : State} (hb : s₂.gpr .ebx = arg s₀ 7)
    (hwr : s₂.wr = frameR s₀ :: s₀.wr) :
    WP isa (.block (seedLanes p)) s₂ fun s => Regs s₂ s ∧ Frame [LANES s₀] s₂.mem s.mem ∧
      ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA k)) p.n = bytesAt s₂.mem (at' (SA s₀) Layout.oPkSeed) p.n ∧
        bytesAt s.mem (at' (SA s₀) (Layout.laneB k)) p.n = bytesAt s₂.mem (at' (SA s₀) Layout.oPkSeed) p.n := by
  have hn := hP.n32
  have hs : scrLen = 65536 := rfl
  have lt : ∀ j < 4, Layout.laneA j + p.n ≤ 2 ^ 64 ∧ Layout.laneB j + p.n ≤ 2 ^ 64 := fun j hj => by
    have := Ctx.laneA_le hj hn; have := Ctx.laneB_le hj hn; omega_arith
  have dPk : (LANES s₀).Disjoint ⟨at' (SA s₀) Layout.oPkSeed, p.n⟩ :=
    Offset.disjoint _ (.inr (by simp only [Layout.oPkSeed, Layout.oKeys, Layout.oA]; omega_arith)) (by decide)
      (by simp only [Layout.oPkSeed, Layout.oKeys]; omega_arith)
  refine wp_range_flatMap (M := isa) (fun k s => Regs s₂ s ∧ Frame [LANES s₀] s₂.mem s.mem ∧
      ∀ k' < k, bytesAt s.mem (at' (SA s₀) (Layout.laneA k')) p.n = bytesAt s₂.mem (at' (SA s₀) Layout.oPkSeed) p.n ∧
        bytesAt s.mem (at' (SA s₀) (Layout.laneB k')) p.n = bytesAt s₂.mem (at' (SA s₀) Layout.oPkSeed) p.n)
    (fun k s hk ⟨rg, fr, hl⟩ => ?_) 4 (Nat.le_refl _) s₂
    ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have lA := Ctx.laneA_le hk hn
  have lB := Ctx.laneB_le hk hn
  have pk : bytesAt s.mem (at' (SA s₀) Layout.oPkSeed) p.n = bytesAt s₂.mem (at' (SA s₀) Layout.oPkSeed) p.n :=
    bytesAt_frame fr (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dPk.symm) (by omega_arith)
  refine WP.block_append ((copyS_ok hP he (by rw [rg.gpr _ (by decide), hb]) (by rw [rg.wr, hwr])
    (o₁ := Layout.oPkSeed) (o₂ := Layout.laneA k) (by simp only [Layout.oPkSeed, Layout.oKeys]; omega_arith) lA
    (.inr (by simp only [Layout.oPkSeed, Layout.oKeys, Layout.laneA, Layout.oA]; omega_arith))).mono fun s' c₁ => ?_)
  refine (copyS_ok hP he (by rw [c₁.gpr _ (by decide), rg.gpr _ (by decide), hb]) (by rw [c₁.wr, rg.wr, hwr])
    (o₁ := Layout.oPkSeed) (o₂ := Layout.laneB k) (by simp only [Layout.oPkSeed, Layout.oKeys]; omega_arith) lB
    (.inr (by simp only [Layout.oPkSeed, Layout.oKeys, Layout.laneB, Layout.oB]; omega_arith))).mono fun s'' c₂ => ?_
  have dAB : ∀ {k₁ k₂ : Nat}, k₁ < 4 → k₂ < 4 → Region.Disjoint ⟨at' (SA s₀) (Layout.laneA k₁), p.n⟩
      ⟨at' (SA s₀) (Layout.laneB k₂), p.n⟩ := fun h₁ h₂ =>
    Offset.disjoint _ (.inl (by simp only [Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA]; omega_arith))
      (lt _ h₁).1 (lt _ h₂).2
  have pk' : bytesAt s'.mem (at' (SA s₀) Layout.oPkSeed) p.n = bytesAt s.mem (at' (SA s₀) Layout.oPkSeed) p.n :=
    bytesAt_frame c₁.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (dPk.sub_left (laneA_sub hk hn)).symm) (by omega_arith)
  refine ⟨(rg.trans ⟨c₁.gpr, c₁.rd, c₁.wr⟩).trans ⟨c₂.gpr, c₂.rd, c₂.wr⟩,
    (fr.trans (c₁.frame.sub fun r hr => ?_)).trans (c₂.frame.sub fun r hr => ?_), fun k' hk' => ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, laneA_sub hk hn⟩
  · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, laneB_sub hk hn⟩
  have kB : ∀ {a : Nat}, (a = Layout.laneA k' ∨ a = Layout.laneB k') → (a = Layout.laneB k' → k' ≠ k) →
      bytesAt s''.mem (at' (SA s₀) a) p.n = bytesAt s'.mem (at' (SA s₀) a) p.n := fun ha hne =>
    bytesAt_frame c₂.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rcases ha with rfl | rfl
      · exact dAB (by omega_arith) hk
      · exact Offset.disjoint _ (by
          have := hne rfl
          simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega_arith) (lt k' (by omega_arith)).2 (lt k hk).2)
      (by omega_arith)
  by_cases e : k' = k
  · subst e
    refine ⟨?_, ?_⟩
    · rw [kB (.inl rfl) (fun h => absurd h (by
          simp only [Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA, Layout.strideB]; omega_arith)),
        c₁.bytes, pk]
    · rw [c₂.bytes, pk', pk]
  · obtain ⟨hA, hB⟩ := hl k' (by omega_arith)
    refine ⟨?_, ?_⟩
    · rw [kB (.inl rfl) (fun h => absurd h (by
          simp only [Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA, Layout.strideB]; omega_arith)),
        bytesAt_frame c₁.frame (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint _ (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_arith)
            (lt k' (by omega_arith)).1 (lt k hk).1) (by omega_arith), hA]
    · rw [kB (.inr rfl) (fun _ => e), bytesAt_frame c₁.frame (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact (dAB hk (by omega_arith)).symm) (by omega_arith), hB]


/-! ## The two bytes `0 ‖ ctx_len` -/

theorem hdr_bytes (m : Mem) (a : Addr) {c : BitVec 32} (hc : c.toNat < 256) :
    bytesAt (m.writeW a (c * 256)) a 2 = [0, BitVec.ofNat 8 c.toNat] := by
  have e : ∀ i < 2, m.writeW a (c * 256) (a + BitVec.ofNat 64 i) = (c * 256).extractLsb' (8 * i) 8 :=
    fun i hi => writeW_byte _ _ _ (by omega_arith)
  have hv : (c * 256).toNat = c.toNat * 256 := by
    rw [BitVec.toNat_mul, show (256 : BitVec 32).toNat = 256 from rfl, Nat.mod_eq_of_lt (by omega_arith)]
  simp only [bytesAt, List.range, List.range.loop, List.map_cons, List.map_nil]
  rw [e 0 (by decide), e 1 (by decide)]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;> omega_arith

/-! ## The prologue -/

/-- After the prologue's two loads. -/
structure Mid (s₀ s : State) : Prop where
  ebx : s.gpr .ebx = arg s₀ 7
  esi : s.gpr .esi = arg s₀ 0
  esp : s.gpr .esp = E1 s₀
  rd : s.rd = s₀.rd
  wr : s.wr = frameR s₀ :: s₀.wr
  mem : s.mem = (P0 s₀).mem

theorem argIn' (he : Ent p stack s₀) {s : State} (hrd : s.rd = s₀.rd) (hwr : s.wr = frameR s₀ :: s₀.wr)
    {i : Nat} (hi : i < 8) : InRegions (s.rd ++ s.wr) (addr (E1 s₀) (20 + 4 * i)) 4 := by
  rw [argAt_eq, hrd, hwr]
  exact ⟨sArgs s₀ 32, List.mem_append_right _ (List.mem_cons_of_mem _ (by rw [he.pre.wr]; simp)), he.arg_in hi⟩

/-- The prologue's two loads: `scratch` to `ebx`, `sk` to `esi`. -/
theorem pro1_ok (he : Ent p stack s₀) {s : State} (o : Only [.eax] (P0 s₀) s) :
    WP isa (.block [.mov .ebx (.mem Impl.SlhDsa.X86.Shake.aScr), .mov .esi (.mem Impl.SlhDsa.X86.Shake.aSk)]) s
      (Mid s₀) := by
  have hsp : s.gpr .esp = E1 s₀ := by rw [o.gpr _ (by decide), P0_esp]
  have hrd : s.rd = s₀.rd := by rw [o.rd, pushed_rd]
  have hwr : s.wr = frameR s₀ :: s₀.wr := by rw [o.wr, P0_wr]
  have aval : ∀ i < 8, s.mem.readW (addr (E1 s₀) (20 + 4 * i)) 32 = arg s₀ i := fun i hi => by
    rw [argAt_eq, o.mem]; exact p0_arg he hi
  refine wp_ldm (b := .esp) (o := 20 + 4 * 7) hsp (argIn' he hrd hwr (by decide)) fun s₁ u₁ => ?_
  refine wp_ldm (b := .esp) (o := 20 + 4 * 0) (by rw [u₁.other _ (by decide), hsp])
    (by rw [u₁.rd, u₁.wr]; exact argIn' he hrd hwr (by decide)) fun s₂ u₂ => WP.block_nil ?_
  rw [u₁.mem] at u₂
  exact ⟨by rw [u₂.other _ (by decide), u₁.gpr, aval 7 (by decide)], by rw [u₂.gpr, aval 0 (by decide)],
    by rw [u₂.other _ (by decide), u₁.other _ (by decide), hsp], by rw [u₂.rd, u₁.rd, hrd],
    by rw [u₂.wr, u₁.wr, hwr], by rw [u₂.mem, u₁.mem, o.mem]⟩

set_option linter.unusedSimpArgs false in
/-- The rest of the prologue: the keys, the lanes and the two bytes. -/
theorem pro2_ok (hP : PF p) (he : Ent p stack s₀) {s₂ : State} (h : Mid s₀ s₂) :
    WP isa (.block ((List.range 4).flatMap (fun c => copyWords .ebx (Layout.oKeys + 32 * c) .esi (p.n * c) (p.n / 4)) ++
      (seedLanes p ++ ([.mov .eax (.mem Impl.SlhDsa.X86.Shake.aCtxLen), .imul3 .eax .eax 256,
        .store (Impl.MlKem.X86.at_ .ebx Impl.SlhDsa.X86.Shake.oHdr) .eax] : List Instr)))) s₂ (Ctx0 p stack s₀) := by
  have hn := hP.n32
  have hs : scrLen = 65536 := rfl
  have : Layout.oKeys = 3168 := rfl
  have b₂ := h.ebx
  have i₂ := h.esi
  have r₂ := h.rd
  have w₂ := h.wr
  refine WP.block_append ((keys_ok hP he b₂ i₂ r₂ w₂ 4 (Nat.le_refl _)).mono fun s₃ ⟨g₃, f₃, k₃⟩ => ?_)
  refine WP.block_append ((seeds_ok hP he (by rw [g₃.gpr _ (by decide), b₂]) (by rw [g₃.wr, w₂])).mono
    fun s₄ ⟨g₄, f₄, k₄⟩ => ?_)
  have e₄ : ∀ r, r ≠ .eax → s₄.gpr r = s₂.gpr r := fun r h => by rw [g₄.gpr r h, g₃.gpr r h]
  refine wp_ldm (b := .esp) (o := 20 + 4 * 4) (by rw [e₄ _ (by decide), h.esp])
    (argIn' he (by rw [g₄.rd, g₃.rd, r₂]) (by rw [g₄.wr, g₃.wr, w₂]) (by decide))
    fun s₅ u₅ => wp_imul3 fun s₆ u₆ => ?_
  have hHdr : Impl.SlhDsa.X86.Shake.oHdr = 2808 := rfl
  have b₆ : s₆.gpr .ebx = arg s₀ 7 := by rw [u₆.other _ (by decide), u₅.other _ (by decide), e₄ _ (by decide), b₂]
  refine wp_stm (o := Impl.SlhDsa.X86.Shake.oHdr) b₆ (by
      rw [scr_addr he (by omega_arith)]
      exact scr_in (t := s₆) he (by rw [u₆.wr, u₅.wr, g₄.wr, g₃.wr, w₂]) (o := Impl.SlhDsa.X86.Shake.oHdr) (l := 4)
        (by omega_arith)) fun s₇ m₇ => WP.block_nil ?_
  -- the memory, from the push
  have m₂ : s₂.mem = (P0 s₀).mem := h.mem
  have fS₄ : Frame [SC s₀] s₂.mem s₄.mem := by
    refine (f₃.sub fun r hr => ?_).trans (f₄.sub fun r hr => ?_) <;>
      simp only [List.mem_singleton] at hr <;> subst hr <;> refine ⟨_, List.mem_singleton_self _, ?_⟩
    · exact Ent.scr_sub (by simp only [Layout.oKeys]; omega_arith)
    · exact Ent.scr_sub (by simp only [Layout.oA, Layout.oN, Layout.nodeSlots]; omega_arith)
  have fS : Frame [SC s₀] s₂.mem s₇.mem := by
    rw [m₇.mem, u₆.mem, u₅.mem, scr_addr he (by omega_arith)]
    refine fS₄.trans ((frame_writeW (w := 32) _ _ _).sub fun r hr => ?_)
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Ent.scr_sub (by omega_arith)⟩
  have d128 : ∀ {r : Region}, (SC s₀).Disjoint r → Region.Disjoint ⟨at' (SA s₀) Layout.oKeys, 128⟩ r ∧
      (LANES s₀).Disjoint r ∧ Region.Disjoint ⟨at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr, 4⟩ r := fun h =>
    ⟨h.sub_left (Ent.scr_sub (by simp only [Layout.oKeys]; omega_arith)),
      h.sub_left (Ent.scr_sub (by simp only [Layout.oA, Layout.oN, Layout.nodeSlots]; omega_arith)),
      h.sub_left (Ent.scr_sub (by omega_arith))⟩
  have skB : ∀ c < 4, bytesAt s₂.mem (SKA s₀ + BitVec.ofNat 64 (p.n * c)) p.n = chunk (SKb p s₀) p.n c := by
    intro c hc
    have hnc : p.n * c + p.n ≤ 4 * p.n := by
      have := Nat.mul_le_mul_left p.n (show c ≤ 3 by omega_arith); omega_arith
    rw [m₂, p0_bytes he ((he.pre.kSk).sub_right (Offset.sub_base _ (show p.n * c + p.n ≤ p.skLen from hnc)))
      (by omega_arith)]
    exact (chunk_bytesAt (L := p.skLen) _ _ hnc).symm
  have keyA : ∀ c < 4, Region.Disjoint ⟨at' (SA s₀) (Layout.oKeys + 32 * c), p.n⟩ (LANES s₀) ∧
      Region.Disjoint ⟨at' (SA s₀) (Layout.oKeys + 32 * c), p.n⟩ ⟨at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr, 4⟩ :=
    fun c hc => ⟨Offset.disjoint _ (.inl (by simp only [Layout.oKeys, Layout.oA]; omega_arith)) (by omega_arith)
        (by simp only [Layout.oA, Layout.oN, Layout.nodeSlots]; omega_arith),
      Offset.disjoint _ (.inr (by simp only [Layout.oKeys]; omega_arith)) (by omega_arith) (by omega_arith)⟩
  have keys₄ : ∀ c < 4, bytesAt s₇.mem (at' (SA s₀) (Layout.oKeys + 32 * c)) p.n = chunk (SKb p s₀) p.n c := by
    intro c hc
    rw [m₇.mem, scr_addr he (by omega_arith), bytesAt_frame (frame_writeW (w := 32) _ _ _)
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact (keyA c hc).2) (by omega_arith), u₆.mem,
      u₅.mem, bytesAt_frame f₄ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact (keyA c hc).1)
        (by omega_arith), k₃ c hc, skB c hc]
  have seedV : bytesAt s₃.mem (at' (SA s₀) Layout.oPkSeed) p.n = chunk (SKb p s₀) p.n 2 := by
    rw [show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl, k₃ 2 (by decide), skB 2 (by decide)]
  have hdrD : ∀ {o : Nat}, o + p.n ≤ Layout.oN → Layout.oA ≤ o →
      Region.Disjoint ⟨at' (SA s₀) o, p.n⟩ ⟨at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr, 4⟩ := fun h₁ h₂ =>
    Offset.disjoint _ (.inr (by simp only [Layout.oA] at h₂; omega_arith))
      (by simp only [Layout.oN, Layout.nodeSlots] at h₁; omega_arith) (by omega_arith)
  refine ⟨by rw [m₇.rd, u₆.rd, u₅.rd, g₄.rd, g₃.rd, r₂], by rw [m₇.wr, u₆.wr, u₅.wr, g₄.wr, g₃.wr, w₂],
    by rw [m₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), e₄ _ (by decide), h.esp], by rw [m₇.gpr, b₆], fun i hi => ?_, ?_, keys₄, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · rw [readW_frame fS fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (he.sc_args.sub_right (Ent.sub_of_contains (he.arg_in hi))).symm, m₂]
    exact p0_arg he hi
  · rw [← m₂]; exact fS.sub fun r hr => ⟨r, by simp at hr; subst hr; simp, fun _ h => h⟩
  · rw [m₇.mem, scr_addr he (by omega_arith), bytesAt_frame (frame_writeW (w := 32) _ _ _)
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hdrD (by have := Ctx.laneA_le hk hn; simp only [Layout.laneA, Layout.oA, Layout.strideA, Layout.oN,
          Layout.nodeSlots]; omega_arith) (by simp only [Layout.laneA]; omega_arith)) (by omega_arith), u₆.mem, u₅.mem,
      (k₄ k hk).1, seedV]
  · rw [m₇.mem, scr_addr he (by omega_arith), bytesAt_frame (frame_writeW (w := 32) _ _ _)
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hdrD (by simp only [Layout.laneB, Layout.oB, Layout.strideB, Layout.oN, Layout.nodeSlots]; omega_arith)
          (by simp only [Layout.laneB, Layout.oA, Layout.oB]; omega_arith)) (by omega_arith), u₆.mem, u₅.mem,
      (k₄ k hk).2, seedV]
  · have v₄ : s₄.mem.readW (addr (E1 s₀) (20 + 4 * 4)) 32 = arg s₀ 4 := by
      rw [argAt_eq, readW_frame fS₄ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (he.sc_args.sub_right (Ent.sub_of_contains (he.arg_in (by decide)))).symm, m₂]
      exact p0_arg he (by decide)
    rw [m₇.mem, scr_addr he (by omega_arith), u₆.gpr, u₅.gpr, v₄]
    exact hdr_bytes _ _ he.ctx


theorem pro1_taint : (VG.X86.taint.check (τr [.esp]) (.block [.mov .ebx (.mem Impl.SlhDsa.X86.Shake.aScr),
    .mov .esi (.mem Impl.SlhDsa.X86.Shake.aSk)]) (.block [] 1024)).isSome = true := rfl

theorem pro2_taint (hP : PF p) : (VG.X86.taint.check (τr [.esp, .ebx, .esi]) (.block
    ((List.range 4).flatMap (fun c => copyWords .ebx (Layout.oKeys + 32 * c) .esi (p.n * c) (p.n / 4)) ++
      (seedLanes p ++ ([.mov .eax (.mem Impl.SlhDsa.X86.Shake.aCtxLen), .imul3 .eax .eax 256,
        .store (Impl.MlKem.X86.at_ .ebx Impl.SlhDsa.X86.Shake.oHdr) .eax] : List Instr)))) (.block [] 1024)).isSome = true := by
  simp only [seedLanes]
  rcases hP.n with h | h <;> rw [h] <;> rfl

/-- The prologue, as a piece. -/
theorem pro_piece (hP : PF p) :
    Piece (Ent p stack) (SPub p) (fun s₀ s => Only [.eax] (P0 s₀) s) (Ctx0 p stack) (.block (signPro p)) :=
  Piece.blockApp (Piece.seq
    (Piece.taint [.esp] (fun s₀ s h₀ o => pro1_ok h₀ o) (fun s₀ s₀' s s' h₀ h₀' hq o o' r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [o.gpr _ (by decide), o'.gpr _ (by decide), P0_esp, P0_esp, E0, E0, hq.esp]) pro1_taint)
    (Piece.taint [.esp, .ebx, .esi] (fun s₀ s h₀ h => pro2_ok hP h₀ h)
      (fun s₀ s₀' s s' h₀ h₀' hq h h' r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [h.esp, h'.esp, E1, E1, E0, E0, hq.esp]
        · rw [h.ebx, h'.ebx, hq.args 7 (by decide)]
        · rw [h.esi, h'.esi, hq.args 0 (by decide)]) (pro2_taint hP)))

end

end VG.Proof.SlhDsa.X86.Sign
