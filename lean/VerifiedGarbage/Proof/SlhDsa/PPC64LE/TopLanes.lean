module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopShared
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: the lanes' `PK.seed` and addresses

The blocks the functions the Rust code calls share, in `scratch` (`r19`):
`seedLanes_ok` (`PK.seed` to every lane, each doubleword loaded once and
stored to the eight lanes) and `treeLanes_ok` (every lane's layer and tree
addresses, stored byte-reversed with `stwbrx` and `stdbrx` in the first lane,
whose two doublewords are then copied to the other seven), as AArch64's
(`Proof/SlhDsa/AArch64/TopLanes.lean`); and the copies of doublewords as a
step of a block (`copyK`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Top

open VG VG.PPC64LE
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest wp_li wp_sw)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_stwbrx wp_stdbrx wp_ld wp_std CopyPost copyWords_ok bytesAt_ext bytesAt_frame
  bytesAt_writeW32 rev32_bytes writeW64_in byte_readW64 frame_writeW toNat_setWidth32)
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

theorem laneOff_eq (c : Nat) : Shake.laneOff c = if c % 2 = 0 then 3216 + 128 * (c / 2) else 3728 + 2208 * (c / 2) := by
  simp only [Shake.laneOff, laneA_eq, laneB_eq]

theorem laneOff_mem {n c : Nat} (hc : c < 8) (S : Addr) :
    (⟨at' S (Shake.laneOff c), n⟩ : Region) ∈ seedRegions n S := by
  simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨c / 2, by omega, ?_⟩
  simp only [Shake.laneOff]; split
  · exact .inl rfl
  · exact .inr rfl

/-- After doublewords `0 … w - 1` of `PK.seed` to every lane, and doubleword
`w` to the lanes before `c`. -/
structure SeedW (n : Nat) (s : State) (S : Addr) (w c : Nat) (t : State) : Prop where
  keep : Keep [.r7] s t
  frame : Frame (seedRegions n S) s.mem t.mem
  done : ∀ c' < 8, ∀ q < n, (q < 8 * w ∨ (q < 8 * w + 8 ∧ c' < c)) →
    t.mem (at' S (Shake.laneOff c') + BitVec.ofNat 64 q) = s.mem (at' S Layout.oPkSeed + BitVec.ofNat 64 q)

/-- The store of doubleword `w` of `PK.seed` (in `r7`) to lane `c`. -/
private theorem seedStore_ok {n : Nat} (hn32 : n ≤ 32) {S : Addr} {w c : Nat} (hw8 : 8 * w + 8 ≤ n)
    (hc : c < 8) (hS : s.gpr .r19 = S) (hwS : (⟨S, scratchLen⟩ : Region) ∈ s.wr) {t : State}
    (ht : SeedW n s S w c t)
    (h7 : ∀ d < 8, (t.gpr .r7).extractLsb' (8 * d) 8 = s.mem (at' S Layout.oPkSeed + BitVec.ofNat 64 (8 * w + d)))
    {rest : List Instr}
    (k' : ∀ t', SeedW n s S w (c + 1) t' → t'.gpr .r7 = t.gpr .r7 → WP isa (.block rest) t' Q) :
    WP isa (.block (.store .d .r7 .r19 (Shake.laneOff c + 8 * w) :: rest)) t Q := by
  have hl := laneOff_eq c
  have hl1 : Shake.laneOff c + 8 * w + 8 ≤ 11000 := by rw [hl]; split <;> omega
  have hwt : (⟨S, scratchLen⟩ : Region) ∈ t.wr := by rw [ht.keep.wr]; exact hwS
  refine wp_std (a := at' S (Shake.laneOff c + 8 * w)) (by decide) ⟨by omega, by rw [hl]; split <;> omega⟩
    (by rw [ht.keep.gpr .r19 (by decide), hS]) (in_scr hwt (by omega)) fun t₁ m₁ => k' t₁ ?_ (by rw [m₁.gpr])
  have F : Frame [⟨at' S (Shake.laneOff c + 8 * w), 8⟩] t.mem t₁.mem := by
    rw [m₁.mem]; exact frame_writeW (w := 64) _ _ _ (by decide)
  have hsub : Region.Sub ⟨at' S (Shake.laneOff c + 8 * w), 8⟩ ⟨at' S (Shake.laneOff c), n⟩ :=
    Offset.sub S (by omega) (by omega)
  refine ⟨ht.keep.trans ⟨fun r _ => by rw [m₁.gpr], m₁.rd, m₁.wr, m₁.sp⟩,
    ht.frame.trans (F.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, laneOff_mem hc S, hsub⟩),
    fun c' hc' q hq hqc => ?_⟩
  have hl' := laneOff_eq c'
  have hl1' : Shake.laneOff c' + q + 1 ≤ 11000 := by rw [hl']; split <;> omega
  by_cases e : c' = c ∧ 8 * w ≤ q
  · obtain ⟨rfl, hq8⟩ := e
    have hq' : q < 8 * w + 8 := by omega
    rw [m₁.mem, show at' S (Shake.laneOff c') + BitVec.ofNat 64 q =
        at' S (Shake.laneOff c' + 8 * w) + BitVec.ofNat 64 (q - 8 * w) by
          rw [Blocks.ofNat_add', Blocks.ofNat_add', show Shake.laneOff c' + 8 * w + (q - 8 * w) =
            Shake.laneOff c' + q by omega],
      writeW64_in _ _ _ (by omega), h7 _ (by omega), show 8 * w + (q - 8 * w) = q by omega]
  · have hb := F.bytes (R := ⟨at' S (Shake.laneOff c') + BitVec.ofNat 64 q, 1⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        rw [Blocks.ofNat_add']
        exact Offset.disjoint S (by rw [hl, hl']; split <;> split <;> omega) (by omega) (by omega))
      (by show (1 : Nat) ≤ 2 ^ 64; decide) (i := 0) (by show 0 < 1; decide)
    simp only [BitVec.add_zero] at hb
    rw [hb]
    exact ht.done c' hc' q hq (by omega)

/-- `seedLanes`: `PK.seed` (at `oPkSeed`) to every lane of `A` and `B`. -/
theorem seedLanes_ok {p : Spec.SlhDsa.Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S : Addr}
    (hS : s.gpr .r19 = S) (hw : (⟨S, scratchLen⟩ : Region) ∈ s.wr)
    (k : ∀ s', SeedI p.n s S 4 s' → WP isa (.block is) s' Q) :
    WP isa (.block (Shake.seedLanes p ++ is)) s Q := by
  have h8 : 8 * (p.n / 8) = p.n := by omega_using [hn]
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  -- `PK.seed` is apart from every lane
  have pkd : ∀ r ∈ seedRegions p.n S, Region.Disjoint ⟨at' S Layout.oPkSeed, p.n⟩ r := by
    intro r hr
    simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨i, hi, rfl | rfl⟩ := hr
    · exact Offset.disjoint S (by rw [oPkSeed_eq, laneA_eq]; omega_using [hn32])
        (by rw [oPkSeed_eq]; omega_using [hn32]) (by rw [laneA_eq]; omega_using [hn32, hi])
    · exact Offset.disjoint S (by rw [oPkSeed_eq, laneB_eq]; omega_using [hn32])
        (by rw [oPkSeed_eq]; omega_using [hn32]) (by rw [laneB_eq]; omega_using [hn32, hi])
  simp only [Shake.seedLanes]
  refine wp_rangeFlatMap (P := fun w t => SeedW p.n s S w 0 t) (p.n / 8)
    ⟨Rest.refl _ _, Frame.refl _ _, fun _ _ _ _ h => absurd h (by omega)⟩ (fun w hwn t is' ht k' => ?_)
    (fun t ht => k t ⟨ht.keep, ht.frame, fun j hj => ⟨?_, ?_⟩⟩)
  · have hwt : (⟨S, scratchLen⟩ : Region) ∈ t.wr := by rw [ht.keep.wr]; exact hw
    have hw8 : 8 * w + 8 ≤ p.n := by omega
    rw [List.cons_append]
    refine wp_ld (a := at' S (Layout.oPkSeed + 8 * w)) (by decide) ⟨by rw [oPkSeed_eq]; omega, by rw [oPkSeed_eq]; omega⟩
      (by rw [ht.keep.gpr .r19 (by decide), hS]) (in_scr' hwt (by rw [oPkSeed_eq]; omega)) fun t₁ u₁ => ?_
    have v7 : ∀ d < 8, (t₁.gpr .r7).extractLsb' (8 * d) 8 =
        s.mem (at' S Layout.oPkSeed + BitVec.ofNat 64 (8 * w + d)) := fun d hd => by
      rw [u₁.gpr, byte_readW64 _ _ hd, Blocks.ofNat_add', show S + BitVec.ofNat 64 (Layout.oPkSeed + 8 * w + d) =
        at' S Layout.oPkSeed + BitVec.ofNat 64 (8 * w + d) by rw [Blocks.ofNat_add', Nat.add_assoc]]
      exact ht.frame.bytes (R := ⟨at' S Layout.oPkSeed, p.n⟩) pkd (by show p.n ≤ 2 ^ 64; omega)
        (by show 8 * w + d < p.n; omega)
    refine wp_rangeFlatMap (P := fun c u => SeedW p.n s S w c u ∧ u.gpr .r7 = t₁.gpr .r7) 8
      ⟨⟨ht.keep.trans ⟨fun r hr => u₁.other r (by simpa using hr), u₁.rd, u₁.wr, u₁.sp⟩, by rw [u₁.mem]; exact ht.frame,
        fun c' hc' q hq hqc => by rw [u₁.mem]; exact ht.done c' hc' q hq (by omega)⟩, rfl⟩
      (fun c hc u is'' hu k'' => ?_)
      (fun u hu => k' u ⟨hu.1.keep, hu.1.frame, fun c' hc' q hq hqc => hu.1.done c' hc' q hq (by omega)⟩)
    rw [List.cons_append, List.nil_append]
    exact seedStore_ok hn32 hw8 hc hS hw hu.1 (fun d hd => by rw [hu.2]; exact v7 d hd)
      fun t' h' e' => k'' t' ⟨h', by rw [e', hu.2]⟩
  · refine bytesAt_ext fun q hq => ?_
    have := ht.done (2 * j) (by omega) q hq (.inl (by rw [h8]; exact hq))
    rwa [show Shake.laneOff (2 * j) = Layout.laneA j by simp [Shake.laneOff]] at this
  · refine bytesAt_ext fun q hq => ?_
    have := ht.done (2 * j + 1) (by omega) q hq (.inl (by rw [h8]; exact hq))
    rwa [show Shake.laneOff (2 * j + 1) = Layout.laneB j by
      rw [Shake.laneOff, ite_eq_right (show ¬ (2 * j + 1) % 2 = 0 by omega), show (2 * j + 1) / 2 = j by omega]] at this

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

/-- The 16 bytes of two doublewords, little-endian each. -/
def bytes16 (v w : BitVec 64) : List Byte :=
  (List.range 8).map (fun d => v.extractLsb' (8 * d) 8) ++ (List.range 8).map (fun d => w.extractLsb' (8 * d) 8)

/-- Sixteen bytes in memory are the bytes of their two doublewords. -/
theorem bytesAt_bytes16 (m : Mem) (a : Addr) :
    bytesAt m a 16 = bytes16 (m.readW a 64) (m.readW (a + BitVec.ofNat 64 8) 64) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, bytesAt_add, bytes16]
  congr 1
  · simp only [bytesAt]
    exact List.map_congr_left fun d hd => (byte_readW64 m a (List.mem_range.mp hd)).symm
  · simp only [bytesAt]
    exact List.map_congr_left fun d hd => (byte_readW64 m _ (List.mem_range.mp hd)).symm

/-- Two doublewords written: their sixteen bytes. -/
theorem bytesAt_write2 (m : Mem) (a : Addr) (v w : BitVec 64) :
    bytesAt ((m.writeW a v).writeW (a + BitVec.ofNat 64 8) w) a 16 = bytes16 v w := by
  rw [show (16 : Nat) = 8 + 8 from rfl, bytesAt_add, bytes16]
  congr 1
  · rw [bytesAt_frame (frame_writeW _ _ _ (by decide)) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      have := Offset.disjoint a (d := 0) (n := 8) (e := 8) (k := 8) (.inl (by decide)) (by decide) (by decide)
      rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this) (by decide)]
    simp only [bytesAt]
    exact List.map_congr_left fun d hd => writeW64_in _ _ _ (List.mem_range.mp hd)
  · simp only [bytesAt]
    exact List.map_congr_left fun d hd => writeW64_in _ _ _ (List.mem_range.mp hd)

theorem adrsAt_eq {p : Spec.SlhDsa.Params} (c : Nat) : Shake.adrsAt p c = laneAdrs p.n (c / 2) (c % 2) := by
  simp only [Shake.adrsAt, laneAdrs, Shake.layout, Layout.adrsOff]

/-- After the copies of the first lane's two doublewords `v` and `w` to the
lanes before `c`. -/
structure TreeC (n : Nat) (s : State) (S : Addr) (a16 : List Byte) (v w : BitVec 64) (c : Nat) (t : State) :
    Prop where
  keep : Keep [.r7, .r9] s t
  r19 : t.gpr .r19 = S
  r7 : t.gpr .r7 = v
  r9 : t.gpr .r9 = w
  frame : Frame (adrsRegions n S) s.mem t.mem
  done : ∀ k < 4, ∀ b < 2, 2 * k + b < c → bytesAt t.mem (at' S (laneAdrs n k b)) 16 = a16

/-- The copy to lane `c`. -/
private theorem copy_ok {n : Nat} (hn : n ≤ 32) (hn8 : n % 8 = 0) {S : Addr} {a16 : List Byte} {v w : BitVec 64}
    (hvw : bytes16 v w = a16) {c : Nat} (hc : c < 8) {t : State} {rest : List Instr}
    (hw : (⟨S, scratchLen⟩ : Region) ∈ s.wr) (ht : TreeC n s S a16 v w c t)
    (k' : ∀ t', TreeC n s S a16 v w (c + 1) t' → WP isa (.block rest) t' Q) :
    WP isa (.block (([.store .d .r7 .r19 (laneAdrs n (c / 2) (c % 2)),
      .store .d .r9 .r19 (laneAdrs n (c / 2) (c % 2) + 8)] : List Instr) ++ rest)) t Q := by
  have hk : c / 2 < 4 := by omega
  have hb : c % 2 < 2 := by omega
  obtain ⟨l₁, l₂⟩ := laneAdrs_lt (n := n) hn hk hb
  have hwt : (⟨S, scratchLen⟩ : Region) ∈ t.wr := by rw [ht.keep.wr]; exact hw
  have ho : laneAdrs n (c / 2) (c % 2) % 4 = 0 := by
    simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> omega
  have ho8 : (laneAdrs n (c / 2) (c % 2) + 8) % 4 = 0 := by omega
  simp only [List.cons_append, List.nil_append]
  refine wp_std (a := at' S (laneAdrs n (c / 2) (c % 2))) (by decide) ⟨by omega, ho⟩ (by rw [ht.r19])
    (in_scr hwt (by omega)) fun t₁ m₁ => ?_
  refine wp_std (a := at' S (laneAdrs n (c / 2) (c % 2) + 8)) (by decide) ⟨by omega, ho8⟩
    (by rw [m₁.gpr, ht.r19]) (by rw [m₁.wr]; exact in_scr hwt (by omega)) fun t₂ m₂ => k' t₂ ?_
  have hm : t₂.mem = (t.mem.writeW (at' S (laneAdrs n (c / 2) (c % 2))) v).writeW
      (at' S (laneAdrs n (c / 2) (c % 2)) + BitVec.ofNat 64 8) w := by
    rw [m₂.mem, m₁.gpr, m₁.mem, ht.r7, ht.r9, Blocks.ofNat_add']
  have F : Frame [⟨at' S (laneAdrs n (c / 2) (c % 2)), 16⟩] t.mem t₂.mem := by
    rw [hm]
    have s1 : Region.Sub ⟨at' S (laneAdrs n (c / 2) (c % 2)), 8⟩ ⟨at' S (laneAdrs n (c / 2) (c % 2)), 16⟩ :=
      Region.sub_prefix (by decide)
    have s2 : Region.Sub ⟨at' S (laneAdrs n (c / 2) (c % 2)) + BitVec.ofNat 64 8, 8⟩
        ⟨at' S (laneAdrs n (c / 2) (c % 2)), 16⟩ := Offset.sub_base _ (by decide)
    exact ((frame_writeW t.mem _ v (by decide)).sub (rs' := [⟨at' S (laneAdrs n (c / 2) (c % 2)), 16⟩])
      fun r hr => ⟨_, List.mem_singleton_self _, by simp only [List.mem_singleton] at hr; subst hr; exact s1⟩).trans
      ((frame_writeW _ _ w (by decide)).sub (rs' := [⟨at' S (laneAdrs n (c / 2) (c % 2)), 16⟩])
      fun r hr => ⟨_, List.mem_singleton_self _, by simp only [List.mem_singleton] at hr; subst hr; exact s2⟩)
  have g : ∀ r, t₂.gpr r = t.gpr r := fun r => by rw [m₂.gpr, m₁.gpr]
  refine ⟨ht.keep.trans ⟨fun r _ => g r, by rw [m₂.rd, m₁.rd], by rw [m₂.wr, m₁.wr], by rw [m₂.sp, m₁.sp]⟩,
    by rw [g, ht.r19], by rw [g, ht.r7], by rw [g, ht.r9],
    ht.frame.trans (frame_sub F (mem_adrsRegions hk hb)), fun k₀ hk₀ b₀ hb₀ hc₀ => ?_⟩
  by_cases e : 2 * k₀ + b₀ = c
  · obtain ⟨rfl, rfl⟩ : k₀ = c / 2 ∧ b₀ = c % 2 := by omega
    rw [hm, bytesAt_write2, hvw]
  · rw [bytesAt_frame F (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      have := laneAdrs_lt (n := n) hn hk₀ hb₀
      exact Offset.disjoint S (laneAdrs_disj hn hk₀ hk hb₀ hb (by omega)) (by omega) (by omega)) (by decide)]
    exact ht.done k₀ hk₀ b₀ hb₀ (by omega)

/-- `treeLanes p layer tree`: every lane's layer and tree addresses, the
16 bytes `layerTree L T` of the layer `L` (below `2³²`) in `layer` and the
tree `T` in `tree`, through `r7` and `r9`: the first lane's stores
(`lane_ok`), then the copies of its two doublewords to the others
(`copy_ok`). -/
theorem treeLanes_ok {p : Spec.SlhDsa.Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {layer tree : Reg}
    (hl : layer ≠ .r7 ∧ layer ≠ .r9) (htr : tree ≠ .r7 ∧ tree ≠ .r9)
    {S : Addr} (hS : s.gpr .r19 = S) (hw : (⟨S, scratchLen⟩ : Region) ∈ s.wr)
    (hL : (s.gpr layer).toNat < 2 ^ 32)
    (k : ∀ s', Keep [.r7, .r9] s s' → Frame (adrsRegions p.n S) s.mem s'.mem →
      (∀ j < 4, ∀ b < 2, bytesAt s'.mem (at' S (laneAdrs p.n j b)) 16 =
        Proof.SlhDsa.layerTree (s.gpr layer).toNat (s.gpr tree).toNat) → WP isa (.block is) s' Q) :
    WP isa (.block (Shake.treeLanes p layer tree ++ is)) s Q := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  obtain ⟨l₁, l₂⟩ := laneAdrs_lt (n := p.n) hn32 (k := 0) (b := 0) (by decide) (by decide)
  simp only [Shake.treeLanes, adrsAt_eq, Nat.zero_div, Nat.zero_mod, List.cons_append, List.append_assoc]
  refine wp_li (by decide) fun t₀ u₀ => ?_
  have g : ∀ r, r ≠ .r7 → t₀.gpr r = s.gpr r := u₀.other
  refine lane_ok (c := 0) (k := 0) (b := 0) (rest := _ :: _ :: _) hn32 hl htr hL (by decide) (by decide) rfl hw
    ⟨⟨fun r hr => g r (by simp at hr; exact hr.1), u₀.rd, u₀.wr, u₀.sp⟩, by rw [g _ (by decide), hS], u₀.gpr,
      by rw [u₀.mem]; exact Frame.refl _ _, fun _ _ _ _ h => absurd h (by omega)⟩ fun t₁ h₁ => ?_
  have hwt : (⟨S, scratchLen⟩ : Region) ∈ t₁.wr := by rw [h₁.keep.wr]; exact hw
  refine wp_ld (a := at' S (laneAdrs p.n 0 0)) (by decide)
    ⟨by omega, by simp only [laneAdrs, laneA_eq, ite_true]; omega_using [hn]⟩ (by rw [h₁.r19])
    (in_scr' hwt (by omega)) fun t₂ u₂ => ?_
  refine wp_ld (a := at' S (laneAdrs p.n 0 0) + BitVec.ofNat 64 8) (by decide)
    ⟨by omega, by simp only [laneAdrs, laneA_eq, ite_true]; omega_using [hn]⟩
    (by rw [u₂.other _ (by decide), h₁.r19, Blocks.ofNat_add'])
    (by rw [u₂.rd, u₂.wr, Blocks.ofNat_add']; exact in_scr' hwt (by omega)) fun t₃ u₃ => ?_
  have hm : t₃.mem = t₁.mem := by rw [u₃.mem, u₂.mem]
  have h16 : bytes16 (t₁.mem.readW (at' S (laneAdrs p.n 0 0)) 64)
      (t₁.mem.readW (at' S (laneAdrs p.n 0 0) + BitVec.ofNat 64 8) 64) =
      Proof.SlhDsa.layerTree (s.gpr layer).toNat (s.gpr tree).toNat := by
    rw [← bytesAt_bytes16]; exact h₁.done 0 (by decide) 0 (by decide) (by decide)
  have g₃ : ∀ r, r ≠ .r7 → r ≠ .r9 → t₃.gpr r = t₁.gpr r := fun r h7 h9 => by
    rw [u₃.other _ h9, u₂.other _ h7]
  refine wp_rangeFlatMap (P := fun j t => TreeC p.n s S
      (Proof.SlhDsa.layerTree (s.gpr layer).toNat (s.gpr tree).toNat)
      (t₁.mem.readW (at' S (laneAdrs p.n 0 0)) 64) (t₁.mem.readW (at' S (laneAdrs p.n 0 0) + BitVec.ofNat 64 8) 64)
      (j + 1) t) 7
    ⟨h₁.keep.trans ⟨fun r hr => g₃ r (by simp at hr; exact hr.1) (by simp at hr; exact hr.2),
        by rw [u₃.rd, u₂.rd], by rw [u₃.wr, u₂.wr], by rw [u₃.sp, u₂.sp]⟩,
      by rw [g₃ _ (by decide) (by decide), h₁.r19], by rw [u₃.other _ (by decide), u₂.gpr], by rw [u₃.gpr, u₂.mem],
      by rw [hm]; exact h₁.frame, fun k₀ hk₀ b₀ hb₀ hc₀ => by rw [hm]; exact h₁.done k₀ hk₀ b₀ hb₀ hc₀⟩
    (fun j hj t is' ht k' => copy_ok hn32 (by omega_using [hn]) h16 (by omega) hw ht k')
    (fun t ht => k t ht.keep ht.frame fun j hj b hb => ht.done j hj b hb (by omega))

end

end VG.Proof.SlhDsa.PPC64LE.Top
