module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopShared
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: the lanes' `PK.seed` and addresses

The blocks the functions the Rust code calls share, in `scratch` (`r19`):
`seedLanes_ok` (`PK.seed` to every lane) and `treeLanes_ok` (every lane's
layer and tree addresses, stored byte-reversed with `stwbrx` and `stdbrx`),
as AArch64's (`Proof/SlhDsa/AArch64/TopLanes.lean`); and the copies of
doublewords as a step of a block (`copyK`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Top

open VG VG.PPC64LE
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest wp_li wp_sw)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_stwbrx wp_stdbrx CopyPost copyWords_ok bytesAt_ext bytesAt_frame
  bytesAt_writeW32 rev32_bytes writeW64_in frame_writeW toNat_setWidth32)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (laneA_eq laneB_eq in_scr in_scr')
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- The blocks of a `flatMap` over `range K` followed by `is`, one at a time. -/
theorem wp_rangeFlatMap {f : Nat → List Instr} {P : Nat → State → Prop} :
    ∀ (K : Nat) {s : State} {is : List Instr}, P 0 s →
      (∀ j < K, ∀ t (is' : List Instr), P j t → (∀ t', P (j + 1) t' → WP isa (.block is') t' Q) →
        WP isa (.block (f j ++ is')) t Q) →
      (∀ t, P K t → WP isa (.block is) t Q) →
      WP isa (.block ((List.range K).flatMap f ++ is)) s Q
  | 0, _, _, h0, _, k => by simpa using k _ h0
  | K + 1, _, is, h0, hs, k => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    exact wp_rangeFlatMap K h0 (fun j hj => hs j (by omega_using [hj])) fun t ht => hs K (by omega_using []) t is ht k

/-- A copy's registers. -/
theorem cpKeep {s s' : State} {D Sr : Addr} {l : Nat} (h : CopyPost s s' D Sr l) : Keep [.r7] s s' :=
  ⟨fun r hr => h.gpr r (by simpa using hr), h.rd, h.wr, h.sp⟩

/-- A copy's bytes. -/
theorem cpBytes {s s' : State} {D Sr : Addr} {l : Nat} (h : CopyPost s s' D Sr l) :
    bytesAt s'.mem D l = bytesAt s.mem Sr l :=
  bytesAt_ext fun i hi => h.bytes i hi

/-- `copyWords t d₂ sr d₁ w`, then `is`. -/
theorem copyK {t sr : Reg} (ht : t ≠ .r7 ∧ t ≠ .r0) (hs : sr ≠ .r7 ∧ sr ≠ .r0) {d₁ d₂ w : Nat}
    (hd₁ : d₁ % 8 = 0) (hd₂ : d₂ % 8 = 0) (hsrc : InRegions (s.rd ++ s.wr) (s.gpr sr + BitVec.ofNat 64 d₁) (8 * w))
    (hdst : InRegions s.wr (s.gpr t + BitVec.ofNat 64 d₂) (8 * w))
    (hdis : Region.Disjoint ⟨s.gpr t + BitVec.ofNat 64 d₂, 8 * w⟩ ⟨s.gpr sr + BitVec.ofNat 64 d₁, 8 * w⟩)
    (hf₁ : d₁ + 8 * w ≤ 32768) (hf₂ : d₂ + 8 * w ≤ 32768)
    (k : ∀ s', CopyPost s s' (s.gpr t + BitVec.ofNat 64 d₂) (s.gpr sr + BitVec.ofNat 64 d₁) (8 * w) →
      WP isa (.block is) s' Q) :
    WP isa (.block (copyWords t d₂ sr d₁ w ++ is)) s Q :=
  WP.block_append (WP.mono (copyWords_ok ht hs hd₁ hd₂ hsrc hdst hdis hf₁ hf₂) k)

theorem oPkSeed_eq : Layout.oPkSeed = 1728 := rfl

/-- The lanes' `PK.seed`. -/
def seedRegions (n : Nat) (S : Addr) : List Region :=
  (List.range 4).flatMap fun j => [⟨at' S (Layout.laneA j), n⟩, ⟨at' S (Layout.laneB j), n⟩]

/-- After the copies of `PK.seed` to the lanes `j` below `c`. -/
structure SeedI (n : Nat) (s : State) (S : Addr) (c : Nat) (t : State) : Prop where
  keep : Keep [.r7] s t
  frame : Frame (seedRegions n S) s.mem t.mem
  lanes : ∀ j < c, bytesAt t.mem (at' S (Layout.laneA j)) n = bytesAt s.mem (at' S Layout.oPkSeed) n ∧
    bytesAt t.mem (at' S (Layout.laneB j)) n = bytesAt s.mem (at' S Layout.oPkSeed) n

/-- `seedLanes`: `PK.seed` (at `oPkSeed`) to every lane of `A` and `B`. -/
theorem seedLanes_ok {p : Spec.SlhDsa.Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S : Addr}
    (hS : s.gpr .r19 = S) (hw : (⟨S, scratchLen⟩ : Region) ∈ s.wr)
    (k : ∀ s', SeedI p.n s S 4 s' → WP isa (.block is) s' Q) :
    WP isa (.block (Shake.seedLanes p ++ is)) s Q := by
  have h8 : 8 * (p.n / 8) = p.n := by omega_using [hn]
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  simp only [Shake.seedLanes]
  refine wp_rangeFlatMap 4 ⟨Rest.refl _ _, Frame.refl _ _, fun j hj => absurd hj (by omega_using [])⟩
    (fun j hj t is' ht k' => ?_) k
  have g19 : t.gpr .r19 = S := by rw [ht.keep.gpr .r19 (by simp), hS]
  have hwt : (⟨S, scratchLen⟩ : Region) ∈ t.wr := by rw [ht.keep.wr]; exact hw
  -- `PK.seed` is apart from every lane
  have pkd : ∀ r ∈ seedRegions p.n S, Region.Disjoint ⟨at' S Layout.oPkSeed, p.n⟩ r := by
    intro r hr
    simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨i, hi, rfl | rfl⟩ := hr
    · exact Offset.disjoint S (by rw [oPkSeed_eq, laneA_eq]; omega_using [hn32])
        (by rw [oPkSeed_eq]; omega_using [hn32]) (by rw [laneA_eq]; omega_using [hn32, hi])
    · exact Offset.disjoint S (by rw [oPkSeed_eq, laneB_eq]; omega_using [hn32])
        (by rw [oPkSeed_eq]; omega_using [hn32]) (by rw [laneB_eq]; omega_using [hn32, hi])
  have pkt : ∀ {u : State}, Frame (seedRegions p.n S) s.mem u.mem →
      bytesAt u.mem (at' S Layout.oPkSeed) p.n = bytesAt s.mem (at' S Layout.oPkSeed) p.n :=
    fun hf => bytesAt_frame hf pkd (by omega_using [hn32])
  have memA : (⟨at' S (Layout.laneA j), p.n⟩ : Region) ∈ seedRegions p.n S := by
    simp only [seedRegions, List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
  have memB : (⟨at' S (Layout.laneB j), p.n⟩ : Region) ∈ seedRegions p.n S := by
    simp only [seedRegions, List.mem_flatMap, List.mem_range]; exact ⟨j, hj, by simp⟩
  have dA : Region.Disjoint ⟨S + BitVec.ofNat 64 (Layout.laneA j), p.n⟩ ⟨S + BitVec.ofNat 64 Layout.oPkSeed, p.n⟩ :=
    Offset.disjoint S (by rw [laneA_eq, oPkSeed_eq]; omega_using [hn32]) (by rw [laneA_eq]; omega_using [hn32, hj])
      (by rw [oPkSeed_eq]; omega_using [hn32])
  have dB : Region.Disjoint ⟨S + BitVec.ofNat 64 (Layout.laneB j), p.n⟩ ⟨S + BitVec.ofNat 64 Layout.oPkSeed, p.n⟩ :=
    Offset.disjoint S (by rw [laneB_eq, oPkSeed_eq]; omega_using [hn32]) (by rw [laneB_eq]; omega_using [hn32, hj])
      (by rw [oPkSeed_eq]; omega_using [hn32])
  rw [List.append_assoc]
  refine copyK (t := .r19) (sr := .r19) (d₂ := Layout.laneA j) (d₁ := Layout.oPkSeed) (w := p.n / 8)
    (by decide) (by decide) (by rw [oPkSeed_eq]) (by rw [laneA_eq]; omega_using [hn])
    (by rw [g19, h8]; exact in_scr' hwt (by rw [oPkSeed_eq]; omega_using [hn32]))
    (by rw [g19, h8]; exact in_scr hwt (by rw [laneA_eq]; omega_using [hn32, hj]))
    (by rw [g19, h8]; exact dA) (by rw [oPkSeed_eq]; omega_using [h8, hn32])
    (by rw [laneA_eq]; omega_using [h8, hn32, hj]) fun t₁ c₁ => ?_
  have b₁ := cpBytes c₁
  have f₁ := c₁.frame
  rw [g19, h8] at f₁ b₁
  have k₁ := cpKeep c₁
  have g19' : t₁.gpr .r19 = S := by rw [k₁.gpr .r19 (by simp), g19]
  have hwt₁ : (⟨S, scratchLen⟩ : Region) ∈ t₁.wr := by rw [k₁.wr]; exact hwt
  have F₁ : Frame (seedRegions p.n S) s.mem t₁.mem := ht.frame.trans (f₁.mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact memA)
  refine copyK (t := .r19) (sr := .r19) (d₂ := Layout.laneB j) (d₁ := Layout.oPkSeed) (w := p.n / 8)
    (by decide) (by decide) (by rw [oPkSeed_eq]) (by rw [laneB_eq]; omega_using [hn])
    (by rw [g19', h8]; exact in_scr' hwt₁ (by rw [oPkSeed_eq]; omega_using [hn32]))
    (by rw [g19', h8]; exact in_scr hwt₁ (by rw [laneB_eq]; omega_using [hn32, hj]))
    (by rw [g19', h8]; exact dB) (by rw [oPkSeed_eq]; omega_using [h8, hn32])
    (by rw [laneB_eq]; omega_using [h8, hn32, hj]) fun t₂ c₂ => k' t₂ ?_
  have b₂ := cpBytes c₂
  have f₂ := c₂.frame
  rw [g19', h8] at f₂ b₂
  have F₂ : Frame (seedRegions p.n S) s.mem t₂.mem := F₁.trans (f₂.mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact memB)
  have dAB : Region.Disjoint ⟨at' S (Layout.laneA j), p.n⟩ ⟨at' S (Layout.laneB j), p.n⟩ :=
    Offset.disjoint S (by rw [laneA_eq, laneB_eq]; omega_using [hn32, hj]) (by rw [laneA_eq]; omega_using [hn32, hj])
      (by rw [laneB_eq]; omega_using [hn32, hj])
  refine ⟨(ht.keep.trans (k₁.trans (cpKeep c₂))).mono (by simp), F₂, fun i hi => ?_⟩
  by_cases e : i = j
  · subst e
    refine ⟨?_, ?_⟩
    · rw [bytesAt_frame f₂ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dAB)
        (by omega_using [hn32]), b₁, pkt ht.frame]
    · rw [b₂, pkt F₁]
  · have hi' : i < j := by omega_using [hi, e]
    have dA : ∀ r ∈ [(⟨at' S (Layout.laneA j), p.n⟩ : Region)], Region.Disjoint ⟨at' S (Layout.laneA i), p.n⟩ r := by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S (by rw [laneA_eq, laneA_eq]; omega_using [hn32, hj, hi'])
        (by rw [laneA_eq]; omega_using [hn32, hj, hi']) (by rw [laneA_eq]; omega_using [hn32, hj])
    have dB : ∀ r ∈ [(⟨at' S (Layout.laneB j), p.n⟩ : Region)], Region.Disjoint ⟨at' S (Layout.laneB i), p.n⟩ r := by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S (by rw [laneB_eq, laneB_eq]; omega_using [hn32, hj, hi'])
        (by rw [laneB_eq]; omega_using [hn32, hj, hi']) (by rw [laneB_eq]; omega_using [hn32, hj])
    have dAB' : ∀ r ∈ [(⟨at' S (Layout.laneB j), p.n⟩ : Region)], Region.Disjoint ⟨at' S (Layout.laneA i), p.n⟩ r := by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S (by rw [laneA_eq, laneB_eq]; omega_using [hn32, hj, hi'])
        (by rw [laneA_eq]; omega_using [hn32, hj, hi']) (by rw [laneB_eq]; omega_using [hn32, hj])
    have dBA : ∀ r ∈ [(⟨at' S (Layout.laneA j), p.n⟩ : Region)], Region.Disjoint ⟨at' S (Layout.laneB i), p.n⟩ r := by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S (by rw [laneB_eq, laneA_eq]; omega_using [hn32, hj, hi'])
        (by rw [laneB_eq]; omega_using [hn32, hj, hi']) (by rw [laneA_eq]; omega_using [hn32, hj])
    obtain ⟨hA, hB⟩ := ht.lanes i hi'
    refine ⟨?_, ?_⟩
    · rw [bytesAt_frame f₂ dAB' (by omega_using [hn32]), bytesAt_frame f₁ dA (by omega_using [hn32]), hA]
    · rw [bytesAt_frame f₂ dB (by omega_using [hn32]), bytesAt_frame f₁ dBA (by omega_using [hn32]), hB]

/-- Byte `j` of a byte-reversed doubleword. -/
theorem rev64_byteT (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (rev64 x).extractLsb' (8 * i) 8 = x.extractLsb' (8 * (7 - i)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, rev64, BitVec.getLsbD_append]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +arith [hj] <;> (try intro h) <;>
    (try exact absurd h (by omega))

theorem bytesAt_add (m : Mem) (a : Addr) (k l : Nat) :
    bytesAt m a (k + l) = bytesAt m a k ++ bytesAt m (a + BitVec.ofNat 64 k) l := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Blocks.ofNat_add']

/-- The eight bytes of a write of `rev64 x`: `x`, big-endian. -/
theorem bytesAt_rev64 (m : Mem) (a : Addr) (x : BitVec 64) :
    bytesAt (m.writeW a (rev64 x)) a 8 = Spec.SlhDsa.toByte x.toNat 8 := by
  simp only [bytesAt, Spec.SlhDsa.toByte]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  rw [writeW64_in _ _ _ hj', rev64_byteT _ hj']
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show 8 - 1 - j = 7 - j by omega_using [], Nat.pow_mul]

theorem toByte_12 {T : Nat} (hT : T < 2 ^ 64) :
    Spec.SlhDsa.toByte T 12 = Spec.SlhDsa.toByte 0 4 ++ Spec.SlhDsa.toByte T 8 := by
  simp only [Spec.SlhDsa.toByte, show (12 : Nat) = 4 + 8 from rfl, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have : T / 256 ^ (4 + 8 - 1 - i) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hT (by
      rw [show (2 : Nat) ^ 64 = 256 ^ 8 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega_using [hi'])))
    simp only [this, Nat.zero_div]

/-- The 16 bytes of a lane's layer and tree addresses. -/
theorem layerTree_eq {L T : Nat} (hT : T < 2 ^ 64) :
    Proof.SlhDsa.layerTree L T = Spec.SlhDsa.toByte L 4 ++ (Spec.SlhDsa.toByte 0 4 ++ Spec.SlhDsa.toByte T 8) := by
  simp only [Proof.SlhDsa.layerTree, toByte_12 hT]

/-- Lane `k`'s (`b = 0`: `A`, else `B`) address. -/
def laneAdrs (n k b : Nat) : Nat := (if b = 0 then Layout.laneA k else Layout.laneB k) + n

/-- The lanes' layer and tree addresses. -/
def adrsRegions (n : Nat) (S : Addr) : List Region :=
  (List.range 4).flatMap fun k => (List.range 2).map fun b => ⟨at' S (laneAdrs n k b), 16⟩

theorem laneAdrs_lt {n k b : Nat} (hn : n ≤ 32) (hk : k < 4) (_hb : b < 2) :
    3216 + n ≤ laneAdrs n k b ∧ laneAdrs n k b + 16 ≤ 11000 := by
  simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> omega

theorem laneAdrs_disj {n k b k' b' : Nat} (hn : n ≤ 32) (hk : k < 4) (hk' : k' < 4) (hb : b < 2) (hb' : b' < 2)
    (h : 2 * k + b ≠ 2 * k' + b') : laneAdrs n k b + 16 ≤ laneAdrs n k' b' ∨ laneAdrs n k' b' + 16 ≤ laneAdrs n k b := by
  simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> split <;> omega

/-- After the stores of the lanes before `(k, b)` (`2k + b` of them). -/
structure TreeI (n : Nat) (s : State) (S : Addr) (a16 : List Byte) (c : Nat) (t : State) : Prop where
  keep : Keep [.r7, .r9] s t
  r19 : t.gpr .r19 = S
  r7 : t.gpr .r7 = 0
  frame : Frame (adrsRegions n S) s.mem t.mem
  done : ∀ k < 4, ∀ b < 2, 2 * k + b < c → bytesAt t.mem (at' S (laneAdrs n k b)) 16 = a16

theorem mem_adrsRegions {n k b : Nat} {S : Addr} (hk : k < 4) (hb : b < 2) :
    (⟨at' S (laneAdrs n k b), 16⟩ : Region) ∈ adrsRegions n S := by
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨k, hk, b, hb, rfl⟩

theorem frame_sub {rs : List Region} {m m' : Mem} {r : Region} (hf : Frame [r] m m') (hr : r ∈ rs) : Frame rs m m' :=
  hf.mono fun r' h => by simp only [List.mem_singleton] at h; subst h; exact hr

theorem zero_bytes4 : ((List.range 4).map fun d => ((0 : BitVec 64).setWidth 32).extractLsb' (8 * d) 8) =
    Spec.SlhDsa.toByte 0 4 := by decide

/-- The stores of lane `(k, b)`'s address. -/
private theorem lane_ok {n : Nat} (hn : n ≤ 32) {S : Addr} {layer tree : Reg}
    (hl : layer ≠ .r7 ∧ layer ≠ .r9) (htr : tree ≠ .r7 ∧ tree ≠ .r9)
    (hL : (s.gpr layer).toNat < 2 ^ 32)
    {c k b : Nat} (hk : k < 4) (hb : b < 2) (hc : c = 2 * k + b) {t : State} {rest : List Instr}
    (hw : (⟨S, scratchLen⟩ : Region) ∈ s.wr)
    (ht : TreeI n s S (Proof.SlhDsa.layerTree (s.gpr layer).toNat (s.gpr tree).toNat) c t)
    (k' : ∀ t', TreeI n s S (Proof.SlhDsa.layerTree (s.gpr layer).toNat (s.gpr tree).toNat) (c + 1) t' →
      WP isa (.block rest) t' Q) :
    WP isa (.block (([.li .r9 (laneAdrs n k b), .storeRev .w layer .r19 .r9, .store .w .r7 .r19 (laneAdrs n k b + 4),
      .li .r9 (laneAdrs n k b + 8), .storeRev .d tree .r19 .r9] : List Instr) ++ rest)) t Q := by
  obtain ⟨l₁, l₂⟩ := laneAdrs_lt (n := n) hn hk hb
  have hwt : (⟨S, scratchLen⟩ : Region) ∈ t.wr := by rw [ht.keep.wr]; exact hw
  have gl : t.gpr layer = s.gpr layer := ht.keep.gpr _ (by simp [hl.1, hl.2])
  have gt : t.gpr tree = s.gpr tree := ht.keep.gpr _ (by simp [htr.1, htr.2])
  simp only [List.cons_append, List.nil_append]
  refine wp_li (by omega) fun t₁ u₁ => ?_
  refine wp_stwbrx (ea := at' S (laneAdrs n k b)) (by decide) (by rw [u₁.gpr, u₁.other _ (by decide), ht.r19])
    (by rw [u₁.wr]; exact in_scr hwt (by omega)) fun t₂ m₂ => ?_
  refine wp_sw (a := at' S (laneAdrs n k b + 4)) (by decide) (by omega)
    (by rw [m₂.gpr, u₁.other _ (by decide), ht.r19])
    (by rw [m₂.wr, u₁.wr]; exact in_scr hwt (by omega)) fun t₃ m₃ => ?_
  refine wp_li (by omega) fun t₄ u₄ => ?_
  refine wp_stdbrx (ea := at' S (laneAdrs n k b + 8)) (by decide)
    (by rw [u₄.gpr, u₄.other _ (by decide), m₃.gpr, m₂.gpr, u₁.other _ (by decide), ht.r19])
    (by rw [u₄.wr, m₃.wr, m₂.wr, u₁.wr]; exact in_scr hwt (by omega)) fun t₅ m₅ => k' t₅ ?_
  have g : ∀ r, r ≠ .r9 → t₅.gpr r = t.gpr r := fun r h => by
    rw [m₅.gpr, u₄.other _ h, m₃.gpr, m₂.gpr, u₁.other _ h]
  have F : Frame [⟨at' S (laneAdrs n k b), 16⟩] t.mem t₅.mem := by
    have s1 : Region.Sub ⟨at' S (laneAdrs n k b), 4⟩ ⟨at' S (laneAdrs n k b), 16⟩ := Region.sub_prefix (by decide)
    have s2 : Region.Sub ⟨at' S (laneAdrs n k b + 4), 4⟩ ⟨at' S (laneAdrs n k b), 16⟩ := Offset.sub S (by omega) (by omega)
    have s3 : Region.Sub ⟨at' S (laneAdrs n k b + 8), 8⟩ ⟨at' S (laneAdrs n k b), 16⟩ := Offset.sub S (by omega) (by omega)
    have f1 := (frame_writeW t₁.mem (at' S (laneAdrs n k b)) (rev32 ((t₁.gpr layer).setWidth 32)) (by decide)).sub
      (rs' := [⟨at' S (laneAdrs n k b), 16⟩]) fun r hr => ⟨_, List.mem_singleton_self _, by
        simp only [List.mem_singleton] at hr; subst hr; exact s1⟩
    have f2 := (frame_writeW t₂.mem (at' S (laneAdrs n k b + 4)) ((t₂.gpr .r7).setWidth 32) (by decide)).sub
      (rs' := [⟨at' S (laneAdrs n k b), 16⟩]) fun r hr => ⟨_, List.mem_singleton_self _, by
        simp only [List.mem_singleton] at hr; subst hr; exact s2⟩
    have f3 := (frame_writeW t₄.mem (at' S (laneAdrs n k b + 8)) (rev64 (t₄.gpr tree)) (by decide)).sub
      (rs' := [⟨at' S (laneAdrs n k b), 16⟩]) fun r hr => ⟨_, List.mem_singleton_self _, by
        simp only [List.mem_singleton] at hr; subst hr; exact s3⟩
    rw [m₅.mem]; refine Frame.trans ?_ f3
    rw [u₄.mem, m₃.mem]; refine Frame.trans ?_ f2
    rw [m₂.mem, ← u₁.mem]; exact f1
  refine ⟨(ht.keep.trans ⟨fun r hr => g r (by simp at hr; exact hr.2), by rw [m₅.rd, u₄.rd, m₃.rd, m₂.rd, u₁.rd],
      by rw [m₅.wr, u₄.wr, m₃.wr, m₂.wr, u₁.wr], by rw [m₅.sp, u₄.sp, m₃.sp, m₂.sp, u₁.sp]⟩),
    by rw [g _ (by decide), ht.r19], by rw [g _ (by decide), ht.r7],
    ht.frame.trans (frame_sub F (mem_adrsRegions hk hb)), fun k₀ hk₀ b₀ hb₀ hc₀ => ?_⟩
  by_cases e : 2 * k₀ + b₀ = c
  · have ek : k₀ = k ∧ b₀ = b := by omega
    obtain ⟨rfl, rfl⟩ := ek
    have d12 : ∀ r ∈ [(⟨at' S (laneAdrs n k₀ b₀ + 8), 8⟩ : Region)],
        Region.Disjoint ⟨at' S (laneAdrs n k₀ b₀), 4⟩ r := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S (by omega) (by omega) (by omega)
    have d2 : ∀ r ∈ [(⟨at' S (laneAdrs n k₀ b₀ + 8), 8⟩ : Region)],
        Region.Disjoint ⟨at' S (laneAdrs n k₀ b₀ + 4), 4⟩ r := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S (by omega) (by omega) (by omega)
    have d1 : ∀ r ∈ [(⟨at' S (laneAdrs n k₀ b₀ + 4), 4⟩ : Region)],
        Region.Disjoint ⟨at' S (laneAdrs n k₀ b₀), 4⟩ r := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S (by omega) (by omega) (by omega)
    rw [show (16 : Nat) = 4 + (4 + 8) from rfl, bytesAt_add, bytesAt_add, Blocks.ofNat_add', Blocks.ofNat_add',
      Nat.add_assoc, show 4 + 4 = 8 from rfl, layerTree_eq (s.gpr tree).isLt]
    congr 1
    · rw [m₅.mem, u₄.mem, bytesAt_frame (frame_writeW _ _ _ (by decide)) d12 (by decide), m₃.mem,
        bytesAt_frame (frame_writeW _ _ _ (by decide)) d1 (by decide), m₂.mem, u₁.mem, bytesAt_writeW32, rev32_bytes,
        u₁.other _ hl.2, gl, toNat_setWidth32 hL]
    congr 1
    · rw [m₅.mem, u₄.mem, bytesAt_frame (frame_writeW _ _ _ (by decide)) d2 (by decide), m₃.mem, bytesAt_writeW32,
        m₂.gpr, u₁.other _ (by decide), ht.r7]
      exact zero_bytes4
    · rw [m₅.mem, bytesAt_rev64, u₄.other _ htr.2, m₃.gpr, m₂.gpr, u₁.other _ htr.2, gt]
  · rw [bytesAt_frame F (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      have := laneAdrs_lt (n := n) hn hk₀ hb₀
      exact Offset.disjoint S (laneAdrs_disj hn hk₀ hk hb₀ hb (by omega)) (by omega) (by omega)) (by decide)]
    exact ht.done k₀ hk₀ b₀ hb₀ (by omega)

/-- `treeLanes p layer tree`: every lane's layer and tree addresses, the
16 bytes `layerTree L T` of the layer `L` (below `2³²`) in `layer` and the
tree `T` in `tree`, through `r7` and `r9`. -/
theorem treeLanes_ok {p : Spec.SlhDsa.Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {layer tree : Reg}
    (hl : layer ≠ .r7 ∧ layer ≠ .r9) (htr : tree ≠ .r7 ∧ tree ≠ .r9)
    {S : Addr} (hS : s.gpr .r19 = S) (hw : (⟨S, scratchLen⟩ : Region) ∈ s.wr)
    (hL : (s.gpr layer).toNat < 2 ^ 32)
    (k : ∀ s', Keep [.r7, .r9] s s' → Frame (adrsRegions p.n S) s.mem s'.mem →
      (∀ j < 4, ∀ b < 2, bytesAt s'.mem (at' S (laneAdrs p.n j b)) 16 =
        Proof.SlhDsa.layerTree (s.gpr layer).toNat (s.gpr tree).toNat) → WP isa (.block is) s' Q) :
    WP isa (.block (Shake.treeLanes p layer tree ++ is)) s Q := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  simp only [Shake.treeLanes, List.cons_append]
  refine wp_li (by decide) fun t₀ u₀ => ?_
  have g : ∀ r, r ≠ .r7 → t₀.gpr r = s.gpr r := u₀.other
  refine wp_rangeFlatMap (P := fun j t => TreeI p.n s S
      (Proof.SlhDsa.layerTree (s.gpr layer).toNat (s.gpr tree).toNat) (2 * j) t) 4
    ⟨⟨fun r hr => g r (by simp at hr; exact hr.1), u₀.rd, u₀.wr, u₀.sp⟩, by rw [g _ (by decide), hS], u₀.gpr,
      by rw [u₀.mem]; exact Frame.refl _ _, fun _ _ _ _ h => absurd h (by omega)⟩
    (fun j hj t is' ht k' => ?_) (fun t ht => k t ht.keep ht.frame fun j hj b hb => ht.done j hj b hb (by omega))
  refine wp_rangeFlatMap (P := fun b t => TreeI p.n s S
      (Proof.SlhDsa.layerTree (s.gpr layer).toNat (s.gpr tree).toNat) (2 * j + b) t) 2 ht
    (fun b hb t' is'' ht' k'' => ?_) (fun t' ht' => k' t' (by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega]; exact ht'))
  exact lane_ok hn32 hl htr hL hj hb rfl hw ht' k''

end

end VG.Proof.SlhDsa.PPC64LE.Top
