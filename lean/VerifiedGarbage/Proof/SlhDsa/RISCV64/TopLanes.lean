module

-- separate module: what key generation and signing share, which both their proofs import

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Shake
public import VerifiedGarbage.Proof.Framework.RISCV64.Call
public import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
public import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Correct
import VerifiedGarbage.Proof.Sha256.RISCV64.Stream.Common
import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks
meta import VerifiedGarbage.Impl.SlhDsa.RISCV64.Shake

/-!
# SLH-DSA on RISC-V: what the functions the Rust code calls set up in `scratch`

The pieces of `Impl/SlhDsa/RISCV64/Shake.lean` that key generation and
signing share, as weakest preconditions in the style of `Blocks.lean`:

* `prepCall_ok`: `Fns.prepCall`, which makes `work` ready for `thash` with
  the key `PK.seed` at `oPkSeed` (`Thash4Fam.Ready`): nothing for SHAKE
  (`prepOk_shake`), SHA-256's hash value after `PK.seed`'s block for SHA2
  (`prepOk_sha2`, by `Thash4Sha2.prep_ok`);
* `seedLanes_ok`: `PK.seed` copied to every lane;
* `treeLanes_ok`: every lane's layer and tree addresses, `layerTree`, as
  `storeBE`s of the two registers and a zero word between them
  (`adrs16_ok`);
* `env_of`: with them, `Env`, what the internal functions need, and
  `seedRegions_disj`, `adrsRegions_disj`, `ready_frame'` for what the
  lanes' stores miss;
* `copyIn_ok`: the seeds or the private key copied in to `oKeys`;
* `PrepCT`: `prepCall` takes a time that depends only on `scratch`
  (`prepCT_shake`, `prepCT_sha2`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Top

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.Words.RISCV64 (storeBE)

/-! ## Bytes -/

theorem bytesAt_add (m : Mem) (a : Addr) (k l : Nat) :
    bytesAt m a (k + l) = bytesAt m a k ++ bytesAt m (a + BitVec.ofNat 64 k) l := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, addr_add]

/-- The bytes of `writeBytes` where it wrote them. -/
theorem bytesAt_writeBytes (m : Mem) (a : Addr) (xs : List Byte) (h : xs.length < 2 ^ 64) :
    bytesAt (WriteBytes.writeBytes m a xs) a xs.length = xs :=
  bytesAt_eq_of rfl fun i hi => by
    simp only [WriteBytes.writeBytes, Mem.sub_ofNat_toNat a (show i < 2 ^ 64 by omega_using [hi, h]), hi, ite_true]

/-- `storeBE`'s bytes: the value's low `w` bytes, big-endian. -/
theorem beBytes_toByte (w : Nat) (x : BitVec 64) : ByteLoad.beBytes w x = toByte x.toNat w := by
  simp only [ByteLoad.beBytes, toByte]
  refine List.map_congr_left fun j _ => ?_
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

theorem toByte_12 {T : Nat} (hT : T < 2 ^ 64) : toByte T 12 = toByte 0 4 ++ toByte T 8 := by
  simp only [toByte, show (12 : Nat) = 4 + 8 from rfl, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have : T / 256 ^ (4 + 8 - 1 - i) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hT (by
      rw [show (2 : Nat) ^ 64 = 256 ^ 8 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega_using [hi'])))
    simp only [this, Nat.zero_div]

/-- The 16 bytes of a lane's layer and tree addresses. -/
theorem layerTree_eq {L T : Nat} (hT : T < 2 ^ 64) :
    Proof.SlhDsa.layerTree L T = toByte L 4 ++ (toByte 0 4 ++ toByte T 8) := by
  simp only [Proof.SlhDsa.layerTree, toByte_12 hT]

theorem frame_sub {rs : List Region} {m m' : Mem} {r : Region} (hf : Frame [r] m m') (hr : r ∈ rs) : Frame rs m m' :=
  hf.mono fun r' h => by simp only [List.mem_singleton] at h; subst h; exact hr

/-! ## Big-endian stores -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `storeBE w v t0 b d`: the low `w` bytes of `v`, big-endian, at `b + d`,
at any address, through `t0`. -/
theorem storeBE_ok {v b : Reg} (hv : v ≠ .t0) (hb : b ≠ .t0) {w d : Nat} (hw : 0 < w) (hw8 : w ≤ 8)
    (hd : d + w ≤ 2048) (hin : InRegions s.wr (s.gpr b + BitVec.ofNat 64 d) w)
    (k : ∀ s', Keep [.t0] s s' → Frame [⟨s.gpr b + BitVec.ofNat 64 d, w⟩] s.mem s'.mem →
      bytesAt s'.mem (s.gpr b + BitVec.ofNat 64 d) w = toByte (s.gpr v).toNat w → WP isa (.block is) s' Q) :
    WP isa (.block (storeBE w v .t0 b d ++ is)) s Q := by
  rw [WP.block_append_iff]
  refine WP.mono (ByteLoad.storeBE_ok (s := s) (Ne.symm hv) (Ne.symm hb) hw hw8 hd
    fun j hj => by rw [← addr_add]; exact InRegions.sub hin (by omega_using [hj])) fun s' e => ?_
  subst e
  refine k _ ⟨fun g hg => ?_, rfl, rfl, rfl⟩ ?_ ?_
  · rw [RegUpd.gpr_write_of_ne _ _ (by simpa using hg)]
  · rw [RegUpd.mem_write _ _ _]
    exact WriteBytes.writeBytes_frame _ _ _ (by rw [ByteLoad.beBytes_length]; exact Region.contains_self _ _)
  · rw [RegUpd.mem_write _ _ _]
    show bytesAt (WriteBytes.writeBytes s.mem _ (ByteLoad.beBytes w (s.gpr v))) _ w = _
    have := bytesAt_writeBytes s.mem (s.gpr b + BitVec.ofNat 64 d) (ByteLoad.beBytes w (s.gpr v)) (by
      rw [ByteLoad.beBytes_length]; omega_using [hw8])
    rw [ByteLoad.beBytes_length] at this
    rw [this, beBytes_toByte]

/-- A lane's layer and tree addresses at `A = b + d` (4-byte aligned): the
layer `layer` (its low 32 bits) big-endian, the zero word of `t1`, then the
tree `tree` big-endian: `layerTree`. -/
theorem adrs16_ok {b layer tree : Reg} (hb : b ≠ .t0) (hl : layer ≠ .t0) (ht : tree ≠ .t0)
    {d d4 d8 : Nat} (e4 : d4 = d + 4) (e8 : d8 = d + 8) (hd : d + 16 ≤ 2048) {A : Addr}
    (hA : s.gpr b + BitVec.ofNat 64 d = A) (hal : A.toNat % 4 = 0) (hin : InRegions s.wr A 16)
    (h1 : s.gpr .t1 = 0)
    (k : ∀ s', Keep [.t0] s s' → Frame [⟨A, 16⟩] s.mem s'.mem →
      bytesAt s'.mem A 16 = Proof.SlhDsa.layerTree (s.gpr layer).toNat (s.gpr tree).toNat →
      WP isa (.block is) s' Q) :
    WP isa (.block (storeBE 4 layer .t0 b d ++ .store .w .t1 b d4 :: (storeBE 8 tree .t0 b d8 ++ is))) s Q := by
  subst e4 e8
  have hA4 : s.gpr b + BitVec.ofNat 64 (d + 4) = A + BitVec.ofNat 64 4 := by rw [← hA, addr_add]
  have hA8 : s.gpr b + BitVec.ofNat 64 (d + 8) = A + BitVec.ofNat 64 8 := by rw [← hA, addr_add]
  have hin0 : InRegions s.wr (s.gpr b + BitVec.ofNat 64 d) 4 := by
    rw [hA]; have := InRegions.sub hin (k := 0) (m := 4) (by decide); rwa [BitVec.add_zero] at this
  refine storeBE_ok hl hb (by decide) (by decide) (by omega_using [hd]) hin0 fun s₁ k₁ f₁ b₁ => ?_
  rw [hA] at f₁ b₁
  have g₁ : s₁.gpr b = s.gpr b := k₁.get b (by simpa using hb)
  refine wp_sw (a := A + BitVec.ofNat 64 4) (by omega_using [hd]) (by rw [g₁, hA4])
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hal])
    (by rw [k₁.wr]; exact InRegions.sub hin (k := 4) (m := 4) (by decide)) fun s₂ u₂ => ?_
  have g₂ : ∀ r, s₂.gpr r = s₁.gpr r := fun r => by rw [u₂.gpr]
  refine storeBE_ok (s := s₂) ht hb (by decide) (by decide) (by omega_using [hd])
    (by rw [g₂, g₁, hA8, u₂.wr, k₁.wr]; exact InRegions.sub hin (k := 8) (m := 8) (by decide))
    fun s₃ k₃ f₃ b₃ => ?_
  rw [g₂, g₁, hA8] at f₃ b₃
  rw [g₂, k₁.get tree (by simpa using ht)] at b₃
  have f₂ : Frame [⟨A + BitVec.ofNat 64 4, 4⟩] s₁.mem s₂.mem := by rw [u₂.mem]; exact frame_writeW32 _ _ _
  have into : ∀ {m m' : Mem} {r : Region}, Frame [r] m m' → Region.Sub r ⟨A, 16⟩ → Frame [⟨A, 16⟩] m m' :=
    fun hf hs => hf.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact hs⟩
  have hA0 : A = A + BitVec.ofNat 64 0 := (BitVec.add_zero A).symm
  have d48 : ∀ r ∈ [(⟨A + BitVec.ofNat 64 8, 8⟩ : Region)], Region.Disjoint ⟨A, 4⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact Offset.base_disjoint A (by decide) (by decide)
  have d44 : ∀ r ∈ [(⟨A + BitVec.ofNat 64 4, 4⟩ : Region)], Region.Disjoint ⟨A, 4⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact Offset.base_disjoint A (by decide) (by decide)
  have d4 : ∀ r ∈ [(⟨A + BitVec.ofNat 64 8, 8⟩ : Region)], Region.Disjoint ⟨A + BitVec.ofNat 64 4, 4⟩ r :=
    fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint A (by decide) (by decide) (by decide)
  refine k s₃ (((k₁.trans (mupd_keep u₂)).trans k₃).mono (by simp))
    (Frame.trans (into f₁ (fun x hx => by
      simp only [Region.Contains] at hx ⊢; omega_using [hx]))
      (Frame.trans (into f₂ (Offset.sub_base A (by decide))) (into f₃ (Offset.sub_base A (by decide))))) ?_
  rw [show (16 : Nat) = 4 + (4 + 8) from rfl, bytesAt_add, bytesAt_add, addr_add,
    show (4 + 4 : Nat) = 8 from rfl, layerTree_eq (s.gpr tree).isLt, b₃]
  congr 1
  · rw [bytesAt_frame f₃ d48 (by decide), bytesAt_frame f₂ d44 (by decide), b₁]
  congr 1
  rw [bytesAt_frame f₃ d4 (by decide), u₂.mem, bytesAt_writeW32, k₁.get .t1 (by decide), h1]
  exact toByte4_eq _ _ fun j _ => by simp

end

/-! ## The lanes' layer and tree addresses -/

/-- Lane `k`'s (`b = 0`: `A`, else `B`) address. -/
def laneAdrs (n k b : Nat) : Nat := (if b = 0 then Layout.laneA k else Layout.laneB k) + n

/-- The lanes' layer and tree addresses. -/
def adrsRegions (n : Nat) (S : Addr) : List Region :=
  (List.range 4).flatMap fun k => (List.range 2).map fun b => ⟨at' S (laneAdrs n k b), 16⟩

theorem laneAdrs_lt {n k b : Nat} (hn : n ≤ 32) (hk : k < 4) (_hb : b < 2) :
    1024 ≤ laneAdrs n k b ∧ laneAdrs n k b + 16 ≤ 11000 := by
  simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> omega_using [hn, hk]

theorem laneAdrs_al {n k b : Nat} (hn : n % 8 = 0) : laneAdrs n k b % 8 = 0 := by
  simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> omega_using [hn]

theorem laneAdrs_disj {n k b k' b' : Nat} (hn : n ≤ 32) (hk : k < 4) (hk' : k' < 4) (hb : b < 2) (hb' : b' < 2)
    (h : 2 * k + b ≠ 2 * k' + b') :
    laneAdrs n k b + 16 ≤ laneAdrs n k' b' ∨ laneAdrs n k' b' + 16 ≤ laneAdrs n k b := by
  simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> split <;> omega

theorem mem_adrsRegions {n k b : Nat} {S : Addr} (hk : k < 4) (hb : b < 2) :
    (⟨at' S (laneAdrs n k b), 16⟩ : Region) ∈ adrsRegions n S := by
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨k, hk, b, hb, rfl⟩

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `store16 b d`: the 16 bytes `X`, whose doublewords are in `t0` and `t1`,
stored at `D = b + d` (8-byte aligned). -/
theorem store16_ok {b : Reg} {d : Nat} (hd : d + 16 ≤ 2048) {D : Addr} (hD : s.gpr b + BitVec.ofNat 64 d = D)
    (hal : D.toNat % 8 = 0) (hout : InRegions s.wr D 16) {X : List Byte} (hX : X.length = 16)
    (h0 : ∀ r < 8, (s.gpr .t0).extractLsb' (8 * r) 8 = X.getD r 0)
    (h1 : ∀ r < 8, (s.gpr .t1).extractLsb' (8 * r) 8 = X.getD (8 + r) 0)
    (k : ∀ s', Keep [] s s' → Frame [⟨D, 16⟩] s.mem s'.mem → bytesAt s'.mem D 16 = X →
      WP isa (.block is) s' Q) :
    WP isa (.block (Shake.store16 b d ++ is)) s Q := by
  have e : Shake.store16 b d = (List.range 2).flatMap fun j =>
      [.store .d (if j = 0 then Reg.t0 else .t1) b (d + 8 * j)] := rfl
  rw [e, WP.block_append_iff]
  refine WP.mono (words_steps (Rs := []) (w := 2) (D := D) (fun q => X.getD q 0) (by decide)
    fun j hj st k₁ _ _ => ?_) fun s' ⟨k₁, f₁, b₁⟩ => k s' k₁ f₁ (bytesAt_eq_of hX b₁)
  have gb : st.gpr b = s.gpr b := k₁.get b (by simp)
  refine wp_sdo (a := D + BitVec.ofNat 64 (8 * j)) (by omega_using [hd, hj]) (by rw [gb, ← hD, addr_add])
    (al8_add hal j) (by rw [k₁.wr]; exact InRegions.sub hout (by omega_using [hj])) fun s₂ k₂ m₂ =>
      WP.block_nil ⟨k₂, _, m₂, fun r hr => ?_⟩
  rcases (show j = 0 ∨ j = 1 by omega_using [hj]) with rfl | rfl
  · rw [show (if (0 : Nat) = 0 then Reg.t0 else Reg.t1) = .t0 from rfl, k₁.get .t0 (by simp), h0 r hr,
      Nat.mul_zero, Nat.zero_add]
  · rw [show (if (1 : Nat) = 0 then Reg.t0 else Reg.t1) = .t1 from rfl, k₁.get .t1 (by simp), h1 r hr]

/-- After the copies of `X` to the lanes `D` holds of (lane `(k, b)`: `b = 0`
for `A`, 1 for `B`). -/
structure CopyI (n : Nat) (s : State) (S : Addr) (X : List Byte) (D : Nat → Nat → Prop) (t : State) : Prop where
  keep : Keep [.t2] s t
  frame : Frame (adrsRegions n S) s.mem t.mem
  done : ∀ k < 4, ∀ b < 2, D k b → bytesAt t.mem (at' S (laneAdrs n k b)) 16 = X

/-- `store16 base d` to lane `(k, b)`: one more lane copied. -/
theorem copyLane_ok {n : Nat} (hn32 : n ≤ 32) (hn8 : n % 8 = 0) {s₀ t : State} {S : Addr} {X : List Byte}
    {D : Nat → Nat → Prop} (hw : (⟨S, 65536⟩ : Region) ∈ s₀.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hal : S.toNat % 8 = 0) (hX : X.length = 16) (h0 : ∀ r < 8, (s₀.gpr .t0).extractLsb' (8 * r) 8 = X.getD r 0)
    (h1 : ∀ r < 8, (s₀.gpr .t1).extractLsb' (8 * r) 8 = X.getD (8 + r) 0)
    (hI : CopyI n s₀ S X D t) {k b : Nat} (hk : k < 4) (hb : b < 2) {base : Reg} {d : Nat} (hd : d + 16 ≤ 2048)
    (hD : t.gpr base + BitVec.ofNat 64 d = at' S (laneAdrs n k b))
    {D' : Nat → Nat → Prop} (hD' : ∀ k' b', D' k' b' → D k' b' ∨ (k' = k ∧ b' = b)) :
    WP isa (.block (Shake.store16 base d)) t (CopyI n s₀ S X D') := by
  obtain ⟨_, a₁⟩ := laneAdrs_lt (n := n) hn32 hk hb
  have hwt : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [hI.keep.wr]; exact hw
  rw [← List.append_nil (Shake.store16 base d)]
  refine store16_ok hd hD (al_at hal (by omega_using [a₁, hfit]) (laneAdrs_al hn8)) (in_scr hwt (by omega_using [a₁]))
    hX (by rw [hI.keep.get .t0 (by decide)]; exact h0) (by rw [hI.keep.get .t1 (by decide)]; exact h1)
    fun t' k' f' v' => WP.block_nil ⟨(hI.keep.trans k').mono (by simp),
      hI.frame.trans (frame_sub f' (mem_adrsRegions hk hb)), fun k₂ hk₂ b₂ hb₂ hd₂ => ?_⟩
  by_cases e : k₂ = k ∧ b₂ = b
  · obtain ⟨rfl, rfl⟩ := e
    exact v'
  · rcases hD' k₂ b₂ hd₂ with h | h
    · obtain ⟨_, c₁⟩ := laneAdrs_lt (n := n) hn32 hk₂ hb₂
      rw [bytesAt_frame f' (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (laneAdrs_disj hn32 hk₂ hk hb₂ hb (by omega_using [e, hb, hb₂]))
          (by omega_using [c₁]) (by omega_using [a₁])) (by decide)]
      exact hI.done k₂ hk₂ b₂ hb₂ h
    · exact absurd h e

/-- `treeLanes p layer tree`: every lane's layer and tree addresses, the 16
bytes `layerTree L T` of the layer `L` in `layer` (its low 32 bits) and the
tree `T` in `tree`, through `t0`–`t2`: to lane `A` 0, then copied to the
others. -/
theorem treeLanes_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {layer tree : Reg}
    (hl : layer ∉ [Reg.t0, .t1, .t2]) (ht : tree ∉ [Reg.t0, .t1, .t2]) {S : Addr} (hS : s.gpr .s2 = S)
    (hw : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hal : S.toNat % 8 = 0)
    (k : ∀ s', Keep [.t0, .t1, .t2] s s' → Frame (adrsRegions p.n S) s.mem s'.mem →
      (∀ j < 4, ∀ b < 2, bytesAt s'.mem (at' S (laneAdrs p.n j b)) 16 =
        Proof.SlhDsa.layerTree (s.gpr layer).toNat (s.gpr tree).toNat) → WP isa (.block is) s' Q) :
    WP isa (.block (Shake.treeLanes p layer tree ++ is)) s Q := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hn8 : p.n % 8 = 0 := by omega_using [hn]
  have hl' : ∀ r ∈ [Reg.t0, .t1, .t2], layer ≠ r := fun r hr e => hl (e ▸ hr)
  have ht' : ∀ r ∈ [Reg.t0, .t1, .t2], tree ≠ r := fun r hr e => ht (e ▸ hr)
  obtain ⟨_, a₁⟩ := laneAdrs_lt (n := p.n) (k := 0) (b := 0) hn32 (by decide) (by decide)
  have eA : Layout.laneA 0 + (Shake.layout p).adrsOff = laneAdrs p.n 0 0 := rfl
  have a₂ : laneAdrs p.n 0 0 + 16 ≤ 1536 := by
    show Layout.laneA 0 + p.n + 16 ≤ 1536; rw [laneA_eq]; omega_using [hn32]
  have alA : (at' S (laneAdrs p.n 0 0)).toNat % 8 = 0 := al_at hal (by omega_using [a₁, hfit]) (laneAdrs_al hn8)
  simp only [Shake.treeLanes, List.cons_append, List.append_assoc]
  refine wp_li (imm := 0) (by decide) fun s₀ u₀ => ?_
  have hw₀ : (⟨S, 65536⟩ : Region) ∈ s₀.wr := by rw [u₀.wr]; exact hw
  have g₀l : s₀.gpr layer = s.gpr layer := u₀.other layer (hl' _ (by decide))
  have g₀t : s₀.gpr tree = s.gpr tree := u₀.other tree (ht' _ (by decide))
  refine adrs16_ok (A := at' S (laneAdrs p.n 0 0)) (by decide) (hl' _ (by decide)) (ht' _ (by decide)) rfl rfl
    (by rw [eA]; omega_using [a₂]) (by rw [u₀.other .s2 (by decide), hS, eA])
    (by omega_using [alA]) (in_scr hw₀ (by omega_using [a₁])) (by rw [u₀.gpr]; decide) fun s₁ k₁ f₁ v₁ => ?_
  have g₁S : s₁.gpr .s2 = S := by rw [k₁.get .s2 (by decide), u₀.other .s2 (by decide), hS]
  have hw₁ : (⟨S, 65536⟩ : Region) ∈ s₁.wr := by rw [k₁.wr]; exact hw₀
  refine wp_ldo (t := .t0) (a := at' S (laneAdrs p.n 0 0)) (by rw [eA]; omega_using [a₂]) (by rw [g₁S, eA])
    alA (in_scr' hw₁ (by omega_using [a₁])) fun s₂ o₂ e₂ => ?_
  refine wp_ldo (t := .t1) (a := at' S (laneAdrs p.n 0 0 + 8)) (by rw [eA]; omega_using [a₂])
    (by rw [o₂.get .s2 (by decide), g₁S, eA])
    (al_at hal (by omega_using [a₁, hfit]) (by have := laneAdrs_al (n := p.n) (k := 0) (b := 0) hn8; omega_using [this]))
    (by rw [o₂.rd, o₂.wr]; exact in_scr' hw₁ (by omega_using [a₁])) fun s₃ o₃ e₃ => ?_
  have m₃ : s₃.mem = s₁.mem := by rw [o₃.mem, o₂.mem]
  have hw₃ : (⟨S, 65536⟩ : Region) ∈ s₃.wr := by rw [o₃.wr, o₂.wr]; exact hw₁
  have g₃S : s₃.gpr .s2 = S := by rw [o₃.get .s2 (by decide), o₂.get .s2 (by decide), g₁S]
  have hX : (Proof.SlhDsa.layerTree (s₀.gpr layer).toNat (s₀.gpr tree).toNat).length = 16 := by
    rw [← v₁, bytesAt_length]
  have h0 : ∀ r < 8, (s₃.gpr .t0).extractLsb' (8 * r) 8 =
      (Proof.SlhDsa.layerTree (s₀.gpr layer).toNat (s₀.gpr tree).toNat).getD r 0 := fun r hr => by
    rw [o₃.get .t0 (by decide), e₂, byte_readW64 _ _ hr, ← v₁, bytesAt_getD _ _ (by omega_using [hr])]
  have h1 : ∀ r < 8, (s₃.gpr .t1).extractLsb' (8 * r) 8 =
      (Proof.SlhDsa.layerTree (s₀.gpr layer).toNat (s₀.gpr tree).toNat).getD (8 + r) 0 := fun r hr => by
    rw [e₃, o₂.mem, byte_readW64 _ _ hr, ← v₁, bytesAt_getD _ _ (by omega_using [hr]), at_add, at_add,
      Nat.add_assoc]
  rw [List.nil_append, WP.block_append_iff]
  refine WP.mono (wp_range_flatMap
    (P := fun j t => CopyI p.n s₃ S (Proof.SlhDsa.layerTree (s₀.gpr layer).toNat (s₀.gpr tree).toNat)
      (fun k b => b = 0 ∧ k ≤ j) t) 3
    ⟨Keep.refl _ _, Frame.refl _ _, fun k _ b _ ⟨eb, ek⟩ => by
      obtain rfl : k = 0 := by omega_using [ek]
      subst eb; rw [m₃]; exact v₁⟩
    fun j hj t hI => copyLane_ok hn32 hn8 hw₃ hfit hal hX h0 h1 hI (k := j + 1) (b := 0) (by omega_using [hj])
      (by decide) (by show Layout.laneA (j + 1) + p.n + 16 ≤ 2048; rw [laneA_eq]; omega_using [hj, hn32])
      (by rw [hI.keep.get .s2 (by decide), g₃S]; rfl)
      fun k' b' ⟨e0, ek⟩ => if h : k' ≤ j then .inl ⟨e0, h⟩ else .inr ⟨by omega_using [h, ek], e0⟩)
    fun t hI => ?_
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap
    (P := fun j t => CopyI p.n s₃ S (Proof.SlhDsa.layerTree (s₀.gpr layer).toNat (s₀.gpr tree).toNat)
      (fun k b => b = 0 ∨ (b = 1 ∧ k < j)) t) 4
    ⟨hI.keep, hI.frame, fun k hk b hb h => hI.done k hk b hb (by
      rcases h with h | h
      · exact ⟨h, by omega_using [hk]⟩
      · exact absurd h.2 (by omega_using []))⟩
    fun j hj t hI => ?_) fun t hI => ?_
  · refine lea_ok (.inr (by decide)) (by show Layout.laneB j + p.n < 2 ^ 31; rw [laneB_eq]; omega_using [hj, hn32])
      fun t₁ o₁ e₁ => ?_
    have hI₁ : CopyI p.n s₃ S (Proof.SlhDsa.layerTree (s₀.gpr layer).toNat (s₀.gpr tree).toNat)
        (fun k b => b = 0 ∨ (b = 1 ∧ k < j)) t₁ :=
      ⟨(hI.keep.trans o₁.keep).mono (by simp), by rw [o₁.mem]; exact hI.frame,
        by rw [o₁.mem]; exact hI.done⟩
    exact copyLane_ok hn32 hn8 hw₃ hfit hal hX h0 h1 hI₁ (k := j) (b := 1) hj (by decide) (by decide)
      (by rw [e₁, hI.keep.get .s2 (by decide), g₃S, BitVec.add_zero]; rfl)
      fun k' b' h => by
        rcases h with h | ⟨h₁, h₂⟩
        · exact .inl (.inl h)
        · by_cases e : k' < j
          · exact .inl (.inr ⟨h₁, e⟩)
          · exact .inr ⟨by omega_using [h₂, e], h₁⟩
  · refine k t ?_ ?_ fun j hj b hb => ?_
    · exact (((((upd_only u₀).keep.trans k₁).trans (o₂.keep.trans o₃.keep)).trans hI.keep)).mono (by simp)
    · rw [u₀.mem] at f₁
      exact (frame_sub f₁ (mem_adrsRegions (k := 0) (b := 0) (by decide) (by decide))).trans
        (by rw [← m₃]; exact hI.frame)
    · rw [← g₀l, ← g₀t]
      exact hI.done j hj b hb (by omega_using [hb, hj])

end

/-! ## `PK.seed` in every lane -/

/-- The lanes' `PK.seed`s. -/
def seedRegions (n : Nat) (S : Addr) : List Region :=
  (List.range 4).flatMap fun k => [⟨at' S (Layout.laneA k), n⟩, ⟨at' S (Layout.laneB k), n⟩]

/-- After the copies to the lanes before `c`. -/
structure SeedI (n : Nat) (s : State) (S : Addr) (pk : List Byte) (c : Nat) (t : State) : Prop where
  keep : Keep [.t6, .t2] s t
  frame : Frame (seedRegions n S) s.mem t.mem
  src : bytesAt t.mem (at' S Layout.oPkSeed) n = pk
  done : ∀ k < c, bytesAt t.mem (at' S (Layout.laneA k)) n = pk ∧ bytesAt t.mem (at' S (Layout.laneB k)) n = pk

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `seedLanes p`: `PK.seed`, at `oPkSeed`, copied to every lane, through
`t6` and `t2`. -/
theorem seedLanes_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S : Addr} (hS : s.gpr .s2 = S)
    (hw : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hal : S.toNat % 8 = 0)
    (k : ∀ s', Keep [.t6, .t2] s s' → Frame (seedRegions p.n S) s.mem s'.mem →
      (∀ j < 4, bytesAt s'.mem (at' S (Layout.laneA j)) p.n = bytesAt s.mem (at' S Layout.oPkSeed) p.n ∧
        bytesAt s'.mem (at' S (Layout.laneB j)) p.n = bytesAt s.mem (at' S Layout.oPkSeed) p.n) →
      WP isa (.block is) s' Q) :
    WP isa (.block (Shake.seedLanes p ++ is)) s Q := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have e8 : 8 * (p.n / 8) = p.n := by omega_using [hn]
  have eP : Layout.oPkSeed = 704 := rfl
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (P := SeedI p.n s S (bytesAt s.mem (at' S Layout.oPkSeed) p.n)) 4
    ⟨Keep.refl _ _, Frame.refl _ _, rfl, fun _ h => absurd h (by omega_using [])⟩ fun j hj t hI => ?_)
    fun t hI => k t hI.keep hI.frame hI.done
  have gS : t.gpr .s2 = S := by rw [hI.keep.get .s2 (by decide), hS]
  have hwt : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [hI.keep.wr]; exact hw
  have lA : Layout.laneA j + 128 ≤ 1536 := by rw [laneA_eq]; omega_using [hj]
  have lB : Layout.laneB j + 2208 ≤ 12320 := by rw [laneB_eq]; omega_using [hj]
  have alA : (Layout.laneA j) % 8 = 0 := by rw [laneA_eq]; omega_using []
  have alB : (Layout.laneB j) % 8 = 0 := by rw [laneB_eq]; omega_using []
  have dP : ∀ {o : Nat}, 1024 ≤ o → o + p.n ≤ 65536 →
      Region.Disjoint ⟨at' S o, 8 * (p.n / 8)⟩ ⟨at' S Layout.oPkSeed, 8 * (p.n / 8)⟩ := fun h₁ h₂ =>
    Offset.disjoint S (.inr (by rw [eP, e8]; omega_using [h₁, hn32])) (by omega_using [h₂, hfit, e8])
      (by rw [eP]; omega_using [hn32, hfit, e8])
  have hwP : 8 * (p.n / 8) ≤ 2 ^ 64 := by omega_using [hn32, e8]
  have dAB : Region.Disjoint ⟨at' S (Layout.laneA j), p.n⟩ ⟨at' S (Layout.laneB j), p.n⟩ :=
    Offset.disjoint S (.inl (by rw [laneA_eq, laneB_eq]; omega_using [hn32, hj])) (by omega_using [lA, hn32])
      (by omega_using [lB, hn32, hfit])
  have dPA : Region.Disjoint ⟨at' S Layout.oPkSeed, p.n⟩ ⟨at' S (Layout.laneA j), p.n⟩ := by
    have := dP (o := Layout.laneA j) (by rw [laneA_eq]; omega_using []) (by omega_using [lA, hn32])
    rw [e8] at this; exact this.symm
  have dPB : Region.Disjoint ⟨at' S Layout.oPkSeed, p.n⟩ ⟨at' S (Layout.laneB j), p.n⟩ := by
    have := dP (o := Layout.laneB j) (by rw [laneB_eq]; omega_using []) (by omega_using [lB, hn32])
    rw [e8] at this; exact this.symm
  have one : ∀ {a : Addr} {r : Region}, Region.Disjoint ⟨a, p.n⟩ r → ∀ r' ∈ [r], Region.Disjoint ⟨a, p.n⟩ r' :=
    fun h r' hr' => by simp only [List.mem_singleton] at hr'; subst hr'; exact h
  have memA : (⟨at' S (Layout.laneA j), p.n⟩ : Region) ∈ seedRegions p.n S := by
    simp only [seedRegions, List.mem_flatMap, List.mem_range]; exact ⟨j, hj, List.mem_cons_self⟩
  have memB : (⟨at' S (Layout.laneB j), p.n⟩ : Region) ∈ seedRegions p.n S := by
    simp only [seedRegions, List.mem_flatMap, List.mem_range]
    exact ⟨j, hj, List.mem_cons_of_mem _ List.mem_cons_self⟩
  rw [← List.append_nil (copyWords .t2 0 .s2 Layout.oPkSeed (p.n / 8))]
  simp only [List.append_assoc]
  refine copyWords_ok (t := .s2) (sr := .s2) (by decide) (by decide) (by rw [eP]; omega_using [hn32, e8])
    (by omega_using [lA, hn32, e8]) (by rw [gS]; exact al_at hal (by omega_using [hfit, eP]) (by decide))
    (by rw [gS]; exact al_at hal (by omega_using [hfit, lA]) alA)
    (by rw [gS]; exact ⟨in_scr' hwt (by omega_using [eP, hn32, e8]), in_scr hwt (by omega_using [lA, hn32, e8]),
      dP (by rw [laneA_eq]; omega_using []) (by omega_using [lA, hn32]), hwP⟩) fun t₁ k₁ f₁ v₁ => ?_
  rw [gS, e8] at f₁ v₁
  have g₁ : t₁.gpr .s2 = S := by rw [k₁.get .s2 (by decide), gS]
  refine lea_ok (.inr (by decide)) (by omega_using [lB]) fun t₂ o₂ e₂ => ?_
  rw [g₁] at e₂
  have g₂ : t₂.gpr .s2 = S := by rw [o₂.get .s2 (by decide), g₁]
  have e₀ : t₂.gpr .t2 + BitVec.ofNat 64 0 = at' S (Layout.laneB j) := by rw [e₂, BitVec.add_zero]
  refine copyWords_ok (s := t₂) (t := .t2) (sr := .s2) (by decide) (by decide) (by rw [eP]; omega_using [hn32, e8])
    (by omega_using [hn32, e8]) (by rw [g₂]; exact al_at hal (by omega_using [hfit, eP]) (by decide))
    (by rw [e₀]; exact al_at hal (by omega_using [hfit, lB]) alB)
    (by rw [g₂, e₀]; have hwt₂ : (⟨S, 65536⟩ : Region) ∈ t₂.wr := by rw [o₂.wr, k₁.wr]; exact hwt
        exact ⟨in_scr' hwt₂ (by omega_using [eP, hn32, e8]),
      in_scr hwt₂ (by omega_using [lB, hn32, e8]), dP (by rw [laneB_eq]; omega_using []) (by omega_using [lB, hn32]),
      hwP⟩) fun t₃ k₃ f₃ v₃ => WP.block_nil ?_
  rw [g₂, e₀, e8, o₂.mem] at v₃
  rw [e₀, e8, o₂.mem] at f₃
  have pk₁ : bytesAt t₁.mem (at' S Layout.oPkSeed) p.n = bytesAt s.mem (at' S Layout.oPkSeed) p.n := by
    rw [bytesAt_frame f₁ (one dPA) (by omega_using [hn32]), hI.src]
  refine ⟨((hI.keep.trans k₁).trans (o₂.keep.trans k₃)).mono (by simp),
    hI.frame.trans ((frame_sub f₁ memA).trans (frame_sub f₃ memB)),
    by rw [bytesAt_frame f₃ (one dPB) (by omega_using [hn32]), pk₁], fun k hk => ?_⟩
  by_cases ek : k = j
  · subst ek
    refine ⟨?_, by rw [v₃, pk₁]⟩
    rw [bytesAt_frame f₃ (one dAB) (by omega_using [hn32]), v₁, hI.src]
  · have hk' : k < j := by omega_using [hk, ek]
    have lAk : Layout.laneA k + 128 ≤ 1536 := by rw [laneA_eq]; omega_using [hk', hj]
    have lBk : Layout.laneB k + 2208 ≤ 12320 := by rw [laneB_eq]; omega_using [hk', hj]
    obtain ⟨hA, hB⟩ := hI.done k hk'
    have dd : ∀ {o o' : Nat}, o + p.n ≤ o' ∨ o' + p.n ≤ o → o + p.n ≤ 65536 → o' + p.n ≤ 65536 →
        ∀ r ∈ [(⟨at' S o', p.n⟩ : Region)], Region.Disjoint ⟨at' S o, p.n⟩ r := fun h h₁ h₂ =>
      one (Offset.disjoint S h (by omega_using [h₁, hfit]) (by omega_using [h₂, hfit]))
    refine ⟨?_, ?_⟩
    · rw [bytesAt_frame f₃ (dd (by rw [laneA_eq, laneB_eq]; omega_using [hn32, hk', hj]) (by omega_using [lAk, hn32])
        (by omega_using [lB, hn32])) (by omega_using [hn32]),
        bytesAt_frame f₁ (dd (by rw [laneA_eq, laneA_eq]; omega_using [hn32, hk', hj]) (by omega_using [lAk, hn32])
        (by omega_using [lA, hn32])) (by omega_using [hn32]), hA]
    · rw [bytesAt_frame f₃ (dd (by rw [laneB_eq, laneB_eq]; omega_using [hn32, hk', hj]) (by omega_using [lBk, hn32])
        (by omega_using [lB, hn32])) (by omega_using [hn32]),
        bytesAt_frame f₁ (dd (by rw [laneB_eq, laneA_eq]; omega_using [hn32, hk', hj]) (by omega_using [lBk, hn32])
        (by omega_using [lA, hn32])) (by omega_using [hn32]), hB]

end

/-! ## `prep` -/

/-- What `prepCall` leaves, from `u` with `scratch` at `S`: `work` ready for
`thash` with the key `PK.seed` at `oPkSeed`, and only `work` changed. -/
structure PrepPost (p : Params) (u : State) (S : Addr) (t : State) : Prop where
  rd : t.rd = u.rd
  wr : t.wr = u.wr
  sp : t.sp = u.sp
  cs : ∀ r ∈ preserved, t.gpr r = u.gpr r
  frame : Frame [⟨at' S Layout.oW, workLen⟩] u.mem t.mem
  ready : (famOf p).Ready t.mem (at' S Layout.oW) (bytesAt u.mem (at' S Layout.oPkSeed) p.n)

/-- `prepCall f` makes `work` ready for the family of `p`. -/
def PrepOk (p : Params) (f : Shake.Fns) : Prop :=
  ∀ (u : State) (S : Addr), u.gpr .s2 = S → (⟨S, 65536⟩ : Region) ∈ u.wr → S.toNat + 65536 ≤ 2 ^ 64 →
    S.toNat % 8 = 0 → WP isa (Shake.prepCall f) u (PrepPost p u S)

/-- `prep`'s arguments: `work` in `t3`, `PK.seed` in `t4`. -/
theorem prepArgs_ok {u : State} {S : Addr} (hS : u.gpr .s2 = S) {Q : State → Prop}
    (k : ∀ t, Only [.t3, .t4] u t → t.gpr .t3 = at' S Layout.oW → t.gpr .t4 = at' S Layout.oPkSeed → Q t) :
    WP isa (.block (lea .t3 .s2 Layout.oW ++ ([.addi .t4 .s2 Layout.oPkSeed] : List Instr))) u Q :=
  lea_ok (.inr (by decide)) (by decide) fun t₁ o₁ e₁ => wp_addi (by decide) fun t₂ u₂ =>
    WP.block_nil (k t₂ ((o₁.trans (upd_only u₂)).mono (by simp)) (by rw [u₂.other .t3 (by decide), e₁, hS])
      (by rw [u₂.gpr, o₁.get .s2 (by decide), hS]))

theorem prepOk_shake {p : Params} (hf : p.family = .shake) (set : String) : PrepOk p (Shake.Fns.ofShake p set) :=
  fun u S hS _ _ _ => WP.seq (prepArgs_ok hS fun t o _ _ => WP.block_nil
    ⟨o.rd, o.wr, o.sp, fun r hr => o.get r (by revert hr; revert r; decide), by rw [o.mem]; exact Frame.refl _ _,
      by rw [famOf_shake hf]; trivial⟩)

theorem prep_noFrames : (Thash4Sha2.prep .t3 .t4).noFrames = true := by
  simp only [Thash4Sha2.prep, Code.noFrames, Bool.true_and]
  exact Proof.Sha256.RISCV64.Stream.compress_noFrames

theorem prepOk_sha2 (set : String) : PrepOk sha2_128s (Shake.Fns.ofSha2 sha2_128s set) := by
  intro u S hS hw hfit hal
  have eW : Layout.oW = 2048 := rfl
  have eP : Layout.oPkSeed = 704 := rfl
  have wl : workLen = 1440 := rfl
  refine WP.seq (prepArgs_ok hS fun t o e3 e4 => ?_)
  have hwt : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [o.wr]; exact hw
  have dKW : Region.Disjoint ⟨at' S Layout.oPkSeed, 16⟩ ⟨at' S Layout.oW, workLen⟩ :=
    Offset.disjoint S (.inl (by rw [eP, eW]; decide)) (by omega_using [hfit, eP])
      (by rw [eW, wl]; omega_using [hfit])
  refine WP.narrow (rd := [⟨at' S Layout.oPkSeed, 16⟩]) (wr := [⟨at' S Layout.oW, workLen⟩])
    (Thash4Sha2.prep_ok (s := t.withRegions [⟨at' S Layout.oPkSeed, 16⟩] [⟨at' S Layout.oW, workLen⟩])
      (W := at' S Layout.oW) (K := at' S Layout.oPkSeed)
      (Q := fun t' => (∀ r ∈ preserved, t'.gpr r = t.gpr r) ∧
        Frame [⟨at' S Layout.oW, workLen⟩] t.mem t'.mem ∧
        sha2Fam.Ready t'.mem (at' S Layout.oW) (bytesAt t.mem (at' S Layout.oPkSeed) 16))
      e3 e4 (by rw [toNat_at (by omega_using [hfit, eW]), eW, wl]; omega_using [hfit])
      (al_at hal (by omega_using [hfit, eW]) (by decide)) (al_at hal (by omega_using [hfit, eP]) (by decide))
      (List.mem_singleton_self _) ⟨_, List.mem_cons_self, Region.contains_self _ _⟩ dKW
      (by decide) (by decide) (by decide) (by decide) (by decide)
      fun t' _ _ _ cs fr rdy => ⟨cs, ?_, rdy⟩)
    (Covers.right (Covers.append_left (Covers.one (in_scr hwt (by omega_using [eP])))
      (Covers.one (in_scr hwt (by rw [eW, wl]; omega_using [])))))
    (Covers.one (in_scr hwt (by rw [eW, wl]; omega_using []))) ?_ prep_noFrames
  · have o₁ : Thash4Sha2.oKey = 640 := rfl
    have o₂ : Thash4Sha2.oMid = 1408 := rfl
    have o₅ : Thash4Sha2.oScr = 768 := rfl
    refine fr.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rw [at_add] <;>
      exact Offset.sub S (by omega_using []) (by simp only [eW, wl, o₁, o₂, o₅]; omega_using [])
  · intro t'' hrd hwr hsp fr ⟨cs, _, rdy⟩
    refine ⟨by rw [hrd, o.rd], by rw [hwr, o.wr], by rw [hsp, o.sp],
      fun r hr => (cs r hr).trans (o.get r (by revert hr; revert r; decide)), by rw [← o.mem]; exact fr, ?_⟩
    rw [famOf_sha2 rfl, ← o.mem]
    exact rdy

/-! ## `Env` -/

/-- `Env` from the lanes' `PK.seed`s and addresses, and `work` ready. -/
theorem env_of {p : Params} {m : Mem} {S : Addr} {pk a16 : List Byte}
    (hs : ∀ k < 4, bytesAt m (at' S (Layout.laneA k)) p.n = pk ∧ bytesAt m (at' S (Layout.laneB k)) p.n = pk)
    (ha : ∀ k < 4, ∀ b < 2, bytesAt m (at' S (laneAdrs p.n k b)) 16 = a16)
    (hr : (famOf p).Ready m (at' S Layout.oW) pk) : Env p m S pk a16 :=
  ⟨fun k hk => (hs k hk).1, fun k hk => (hs k hk).2, fun k hk => ha k hk 0 (by decide),
    fun k hk => ha k hk 1 (by decide), hr⟩

/-! ## What the lanes' stores miss -/

/-- A part of `scratch` apart from every lane's `PK.seed`. -/
theorem seedRegions_disj {n : Nat} (hn : n ≤ 32) {S : Addr} (hfit : S.toNat + 65536 ≤ 2 ^ 64) {o l : Nat}
    (hol : o + l ≤ 65536)
    (h : ∀ k < 4, (o + l ≤ Layout.laneA k ∨ Layout.laneA k + n ≤ o) ∧ (o + l ≤ Layout.laneB k ∨ Layout.laneB k + n ≤ o)) :
    ∀ r ∈ seedRegions n S, Region.Disjoint ⟨at' S o, l⟩ r := by
  intro r hr
  simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨k, hk, rfl | rfl⟩ := hr
  · have := (h k hk).1
    exact Offset.disjoint S this (by omega_using [hol, hfit])
      (by have : Layout.laneA k ≤ 1536 := by rw [laneA_eq]; omega_using [hk]
          omega_using [this, hn, hfit])
  · have := (h k hk).2
    exact Offset.disjoint S this (by omega_using [hol, hfit])
      (by have : Layout.laneB k ≤ 12320 := by rw [laneB_eq]; omega_using [hk]
          omega_using [this, hn, hfit])

/-- A part of `scratch` apart from every lane's layer and tree addresses. -/
theorem adrsRegions_disj {n : Nat} (hn : n ≤ 32) {S : Addr} (hfit : S.toNat + 65536 ≤ 2 ^ 64) {o l : Nat}
    (hol : o + l ≤ 65536) (h : ∀ k < 4, ∀ b < 2, o + l ≤ laneAdrs n k b ∨ laneAdrs n k b + 16 ≤ o) :
    ∀ r ∈ adrsRegions n S, Region.Disjoint ⟨at' S o, l⟩ r := by
  intro r hr
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
  obtain ⟨k, hk, b, hb, rfl⟩ := hr
  have := laneAdrs_lt (n := n) hn hk hb
  exact Offset.disjoint S (h k hk b hb) (by omega_using [hol, hfit]) (by omega_using [this, hfit])

/-- `work` stays ready across a frame that misses `thash`'s hash value. -/
theorem ready_frame' {p : Params} {m m' : Mem} {S : Addr} {pk : List Byte} {rs : List Region}
    (hr : (famOf p).Ready m (at' S Layout.oW) pk) (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' S (Layout.oW + Thash4Sha2.oMid), 32⟩ r) :
    (famOf p).Ready m' (at' S Layout.oW) pk := by
  refine (famOf p).ready_frame (fun i hi => ?_) hr
  rw [at_add]
  have := hf.bytes (R := ⟨at' S (Layout.oW + Thash4Sha2.oMid), 32⟩) hd (show 32 ≤ 2 ^ 64 by decide) (i := i) hi
  rwa [at_add, Nat.add_assoc] at this

/-! ## The keys in -/

/-- `K` strings of `n` bytes at `X` (readable, at any address) copied to
`scratch + oKeys + 32c`, through `a5`–`a7`: the seeds, or the private key. -/
theorem copyIn_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {K : Nat} (hK : K ≤ 4) {s : State}
    {S X : Addr} (hS : s.gpr .s2 = S) (hX : s.gpr .a0 = X) (hw : (⟨S, 65536⟩ : Region) ∈ s.wr)
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hal : S.toNat % 8 = 0) (hXr : (⟨X, K * p.n⟩ : Region) ∈ s.rd)
    (hdis : Region.Disjoint ⟨S, 65536⟩ ⟨X, K * p.n⟩) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Keep tmpU s s' → Frame [⟨at' S Layout.oKeys, 128⟩] s.mem s'.mem →
      (∀ c < K, bytesAt s'.mem (at' S (Layout.oKeys + 32 * c)) p.n =
        bytesAt s.mem (X + BitVec.ofNat 64 (p.n * c)) p.n) → WP isa (.block is) s' Q) :
    WP isa (.block ((List.range K).flatMap (fun c => copyWordsU .s2 (Layout.oKeys + 32 * c) .a0 (p.n * c) (p.n / 8)) ++
      is)) s Q := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have e8 : 8 * (p.n / 8) = p.n := by omega_using [hn]
  have eK : Layout.oKeys = 640 := rfl
  have hKn : K * p.n ≤ 4 * 32 := Nat.mul_le_mul hK hn32
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (P := fun c t => Keep tmpU s t ∧ Frame [⟨at' S Layout.oKeys, 128⟩] s.mem t.mem ∧
      ∀ c' < c, bytesAt t.mem (at' S (Layout.oKeys + 32 * c')) p.n = bytesAt s.mem (X + BitVec.ofNat 64 (p.n * c')) p.n)
    K ⟨Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (by omega_using [])⟩ fun c hc t ⟨kt, ft, bt⟩ => ?_)
    fun t ⟨kt, ft, bt⟩ => k t kt ft bt
  show WP isa (.block (copyWordsU .s2 (Layout.oKeys + 32 * c) .a0 (p.n * c) (p.n / 8))) t _
  rw [← List.append_nil (copyWordsU _ _ _ _ _)]
  have gS : t.gpr .s2 = S := by rw [kt.get _ (by decide), hS]
  have gA : t.gpr .a0 = X := by rw [kt.get _ (by decide), hX]
  have hwt : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [kt.wr]; exact hw
  have hrt : (⟨X, K * p.n⟩ : Region) ∈ t.rd := by rw [kt.rd]; exact hXr
  have hnc : p.n * c + p.n ≤ K * p.n :=
    calc p.n * c + p.n = p.n * (c + 1) := (Nat.mul_succ _ _).symm
      _ ≤ p.n * K := Nat.mul_le_mul_left _ hc
      _ = K * p.n := Nat.mul_comm _ _
  have hsrc : bytesAt t.mem (X + BitVec.ofNat 64 (p.n * c)) p.n = bytesAt s.mem (X + BitVec.ofNat 64 (p.n * c)) p.n :=
    bytesAt_frame ft (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hdis.symm.sub_left (Offset.sub_base X hnc)).sub_right (Offset.sub_base S (by rw [eK]; decide)))
      (by omega_using [hn32])
  refine copyWordsU_ok (t := .s2) (sr := .a0) (by decide) (by decide) (by omega_using [hnc, hKn, e8])
    (by rw [eK]; omega_using [hc, hK, hn32, e8])
    (by rw [gS]; exact al_at hal (by omega_using [hfit, eK, hc, hK]) (by rw [eK]; omega_using []))
    (by rw [gA, gS]; exact ⟨⟨_, List.mem_append_left _ hrt, Offset.contains_base X (by omega_using [hnc, e8])
        (by omega_using [hnc, hKn])⟩, in_scr hwt (by rw [eK]; omega_using [hc, hK, hn32, e8]),
      (hdis.sub_left (Offset.sub_base S (by rw [eK]; omega_using [hc, hK, hn32, e8]))).sub_right
        (Offset.sub_base X (by omega_using [hnc, e8])), by omega_using [hn32, e8]⟩)
    fun t' k' f' v' => WP.block_nil ⟨(kt.trans k').mono (by simp), ft.trans ?_, fun c' hc' => ?_⟩
  · rw [gS, e8] at f'
    exact f'.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.sub S (by omega_using []) (by rw [eK]; omega_using [hc, hK, hn32])⟩
  · rw [gS, gA, e8] at v'
    rw [gS, e8] at f'
    by_cases e : c' = c
    · subst e; rw [v', hsrc]
    · rw [bytesAt_frame f' (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (by omega_using [hc', e, hn32]) (by omega_using [hc', hc, hK, hn32, hfit, eK])
          (by omega_using [hc, hK, hn32, hfit, eK])) (by omega_using [hn32])]
      exact bt c' (by omega_using [hc', e])

/-! ## `prep`, in two runs -/

/-- `prepCall f` takes a time that depends only on `scratch`. -/
def PrepCT (f : Shake.Fns) : Prop :=
  ∀ {P : State → State → Prop}, (∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2], x.gpr r = y.gpr r) →
    RelCT isa P (Shake.prepCall f) fun _ _ => True

theorem prepCT_shake (p : Params) (set : String) : PrepCT (Shake.Fns.ofShake p set) := fun hr => by
  show RelCT isa _ (.seq (.block (lea .t3 .s2 Layout.oW ++ ([.addi .t4 .s2 Layout.oPkSeed] : List Instr))) (.block [])) _
  exact taintR _ hr (by taint_decide)

theorem prepCT_sha2 (set : String) : PrepCT (Shake.Fns.ofSha2 sha2_128s set) := fun hr => by
  show RelCT isa _ (.seq (.block (lea .t3 .s2 Layout.oW ++ ([.addi .t4 .s2 Layout.oPkSeed] : List Instr)))
    (Thash4Sha2.prep .t3 .t4)) _
  obtain ⟨h, hc⟩ : ∃ h, (VG.RISCV64.taint.check (Taint.ofRegs [.s2])
      (.seq (.block (lea .t3 .s2 Layout.oW ++ ([.addi .t4 .s2 Layout.oPkSeed] : List Instr))) (Thash4Sha2.prep .t3 .t4)) h).isSome
      = true := by
    taint_decide_sum [VG.Proof.Sha256.RISCV64.compressSum]
  exact taintR _ hr (hc := h) hc

end VG.Proof.SlhDsa.RISCV64.Top
