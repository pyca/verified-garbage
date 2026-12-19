module

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSCode
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSCtx
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, a lane's setup

The setup of one lane `A` for a leaf's private key value (`leafAdrs` with
the type `FORS_PRF`, then `SK.seed` as its message): the four fields of its
address, written big-endian, and the message (`lane1_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout setField setFieldR setFieldM copyWords)
open VG.Impl.SlhDsa.X86.Fors

theorem inR_app {rd wr : List Region} {a : Addr} {n : Nat} (h : InRegions wr a n) : InRegions (rd ++ wr) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem wframe (m : Mem) (a : Addr) (v : BitVec 32) : Frame [⟨a, 4⟩] m (m.writeW a v) :=
  (Frame.refl _ _).writeW (List.mem_singleton_self _) v (Region.contains_self _ _)

/-- Bytes at an offset of `A` apart from a frame at another. -/
theorem keep1 {m m' : Mem} {A : Addr} {d l q l' : Nat} (hf : Frame [⟨A + BitVec.ofNat 64 d, l⟩] m m')
    (h : q + l' ≤ d ∨ d + l ≤ q) (hd : d + l ≤ 2 ^ 64) (hq : q + l' ≤ 2 ^ 64) :
    bytesAt m' (A + BitVec.ofNat 64 q) l' = bytesAt m (A + BitVec.ofNat 64 q) l' :=
  Proof.MlKem.bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint A h hq hd) (by omega_using [hq])

/-- Four words of bytes. -/
theorem bytes16 (m : Mem) (A : Addr) :
    bytesAt m A 16 = bytesAt m A 4 ++ (bytesAt m (A + BitVec.ofNat 64 4) 4 ++
      (bytesAt m (A + BitVec.ofNat 64 8) 4 ++ bytesAt m (A + BitVec.ofNat 64 12) 4)) := by
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add,
    Proof.MlKem.bytesAt_add, Offset.add_add, Offset.add_add]

theorem toNat_ofNat32 {v : Nat} (h : v < 2 ^ 32) : (BitVec.ofNat 32 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- One lane's setup: the address of the private key value of leaf `X + k'`
(the type `FORS_PRF`, the key pair `K`, the height 0, the index `X + k'`)
and `SK.seed`. -/
theorem lane1_wp {n len : Nat} (hn : n = 16 ∨ n = 32) {k' X : Nat} (hk : k' < 4) (hX : X + k' < 2 ^ 32)
    {S E K : BitVec 32} (fit : S.toNat + 65536 ≤ 2 ^ 32)
    {u : State} (hbx : u.gpr .ebx = S) (hsp : u.gpr .esp = E) (hcx : u.gpr .ecx = BitVec.ofNat 32 X)
    (hw : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ u.wr)
    (hin : InRegions (u.rd ++ u.wr) (addr E 24) 4) (hK : u.mem.readW (addr E 24) 32 = K)
    (hd : Region.Disjoint ⟨addr E 24, 4⟩ ⟨S.setWidth 64, 65536⟩)
    {is : List Instr} {Q : State → Prop}
    (k : ∀ u', (∀ r, r ≠ .eax → r ≠ .edx → u'.gpr r = u.gpr r) → u'.rd = u.rd → u'.wr = u.wr →
      Frame [⟨at' (S.setWidth 64) (Layout.laneA k' + n + 16), 16 + n⟩] u.mem u'.mem →
      bytesAt u'.mem (at' (S.setWidth 64) (Layout.laneA k' + n + 16)) 16 =
        toByte 6 4 ++ (toByte K.toNat 4 ++ (toByte 0 4 ++ toByte (X + k') 4)) →
      bytesAt u'.mem (at' (S.setWidth 64) (Layout.laneA k' + n + 32)) n =
        bytesAt u.mem (at' (S.setWidth 64) Layout.oSkSeed) n →
      WP isa (.block is) u' Q) :
    WP isa (.block (leafAdrs ⟨n, len⟩ 6 k' ++
      (copyWords .ebx (Layout.laneA k' + (⟨n, len⟩ : Layout).msgOff) .ebx Layout.oSkSeed (n / 4) ++ is))) u Q := by
  have hn32 : n ≤ 32 := by omega_using [hn]
  have e4 : 4 * (n / 4) = n := by omega_using [hn]
  have hA : Layout.laneA k' + n + 32 + n ≤ 3808 := by rw [laneA_eq]; omega_using [hk, hn32]
  have hA' : 3296 ≤ Layout.laneA k' := by rw [laneA_eq]; omega_using []
  have h64 : (65536 : Nat) ≤ 2 ^ 64 := by decide
  generalize hS64 : S.setWidth 64 = S64 at hw hd k
  have ea : ∀ d, d < 65536 → addr S d = at' S64 d := fun d hd => by rw [← hS64]; exact addr_scr fit hd
  have inS : ∀ d, d + 4 ≤ 65536 → InRegions u.wr (addr S d) 4 := fun d hd => by
    rw [← hS64] at hw; exact in_scr hw fit hd (by decide)
  have inSn : ∀ d m, d + m ≤ 65536 → 0 < m → InRegions u.wr (addr S d) m := fun d m hd hm => by
    rw [← hS64] at hw; exact in_scr hw fit hd hm
  simp only [leafAdrs, Layout.adrsOff, Layout.msgOff, List.append_assoc, List.cons_append, List.nil_append]
  generalize hA16 : Layout.laneA k' + n = a0 at hA hA' k ⊢
  have hm : Layout.laneA k' + (n + 32) = a0 + 32 := by omega_using [hA16]
  -- the type
  refine setField_wp (b := .ebx) (by decide) hbx (inS _ (by omega_using [hA])) fun u₁ g₁ m₁ r₁ w₁ => ?_
  rw [ea _ (by omega_using [hA])] at m₁
  -- the key pair
  have kK : u₁.mem.readW (addr E (20 + 4 * 1)) 32 = K := by
    rw [m₁, ← hK]
    refine (wframe u.mem _ _).readW (r := ⟨addr E 24, 4⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_singleton] at hr; subst hr
    exact hd.sub_right (Offset.sub_base _ (by omega_using [hA]))
  refine setFieldM_wp (b := .ebx) (s := .esp) (by decide) (by rw [g₁ _ (by decide), hbx])
    (by rw [g₁ _ (by decide), hsp]) (by rw [r₁, w₁]; exact hin) (by rw [w₁]; exact inS _ (by omega_using [hA]))
    fun u₂ g₂ m₂ r₂ w₂ => ?_
  rw [ea _ (by omega_using [hA]), kK] at m₂
  -- the height
  refine setField_wp (b := .ebx) (by decide) (by rw [g₂ _ (by decide), g₁ _ (by decide), hbx])
    (by rw [w₂, w₁]; exact inS _ (by omega_using [hA])) fun u₃ g₃ m₃ r₃ w₃ => ?_
  rw [ea _ (by omega_using [hA])] at m₃
  -- the index
  refine wp_mov fun u₄ e₄ => wp_addi fun u₅ e₅ => ?_
  have hdx : u₅.gpr .edx = BitVec.ofNat 32 (X + k') := by
    rw [e₅.gpr, e₄.gpr, g₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), hcx, BitVec.ofNat_add_ofNat]
  refine setFieldR_wp (b := .ebx) (r := .edx) (by decide)
    (by rw [e₅.other _ (by decide), e₄.other _ (by decide), g₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), hbx])
    (by rw [e₅.wr, e₄.wr, w₃, w₂, w₁]; exact inS _ (by omega_using [hA])) fun u₆ g₆ m₆ r₆ w₆ => ?_
  rw [ea _ (by omega_using [hA]), hdx, e₅.mem, e₄.mem] at m₆
  -- `SK.seed`
  have hb₆ : u₆.gpr .ebx = S := by
    rw [g₆ _ (by decide), e₅.other _ (by decide), e₄.other _ (by decide), g₃ _ (by decide), g₂ _ (by decide),
      g₁ _ (by decide), hbx]
  have w₆' : u₆.wr = u.wr := by rw [w₆, e₅.wr, e₄.wr, w₃, w₂, w₁]
  have r₆' : u₆.rd = u.rd := by rw [r₆, e₅.rd, e₄.rd, r₃, r₂, r₁]
  have fS : S.toNat + 65536 ≤ 2 ^ 32 := fit
  refine copy_wp (t := .ebx) (sr := .ebx) (by decide) (by decide) hb₆ hb₆ (by omega_using [fS, hA, hm, e4])
    (by rw [oSkSeed_eq]; omega_using [fS, e4, hn32])
    (by
      rw [w₆']; exact inR_app (inSn _ _ (by rw [oSkSeed_eq]; omega_using [e4, hn32]) (by omega_using [e4, hn])))
    (by rw [w₆']; exact inSn _ _ (by omega_using [e4, hA, hm]) (by omega_using [e4, hn]))
    (by rw [ea _ (by omega_using [hA, hm]), ea _ (by rw [oSkSeed_eq]; omega_using []), e4]
        exact Offset.disjoint _ (.inr (by rw [oSkSeed_eq]; omega_using [hA', hm])) (by omega_using [hA, hm, h64])
          (by rw [oSkSeed_eq]; omega_using [hn32, h64])) fun u₇ g₇ r₇ w₇ f₇ c₇ => k u₇ ?_ ?_ ?_ ?_ ?_ ?_
  · intro r h₁ h₂
    rw [g₇ _ h₁, g₆ _ h₁, e₅.other _ h₂, e₄.other _ h₂, g₃ _ h₁, g₂ _ h₁, g₁ _ h₁]
  · rw [r₇, r₆']
  · rw [w₇, w₆']
  · -- the frame
    have sub : ∀ o l, 16 ≤ o → o + l ≤ 32 + n → Region.Sub ⟨at' S64 (a0 + o), l⟩ ⟨at' S64 (a0 + 16), 16 + n⟩ :=
      fun o l h₁ h₂ => Offset.sub S64 (by omega_using [h₁]) (by omega_using [h₂])
    have s1 : ∀ {m m' : Mem} {o l : Nat}, 16 ≤ o → o + l ≤ 32 + n → Frame [⟨at' S64 (a0 + o), l⟩] m m' →
        Frame [⟨at' S64 (a0 + 16), 16 + n⟩] m m' := fun h₁ h₂ f => f.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, sub _ _ h₁ h₂⟩
    rw [ea _ (by omega_using [hA, hm]), hm, e4] at f₇
    exact (s1 (Nat.le_refl _) (by omega_using []) (m₁ ▸ wframe _ _ _)).trans
      ((s1 (by omega_using []) (by omega_using []) (m₂ ▸ wframe _ _ _)).trans
      ((s1 (by omega_using []) (by omega_using []) (m₃ ▸ wframe _ _ _)).trans
      ((s1 (by omega_using []) (by omega_using []) (m₆ ▸ wframe _ _ _)).trans
      (s1 (by omega_using []) (by omega_using []) f₇))))
  · -- the fields
    rw [ea _ (by omega_using [hA, hm]), hm, e4] at f₇
    have k7 : ∀ o, o + 4 ≤ 32 → bytesAt u₇.mem (at' S64 (a0 + o)) 4 = bytesAt u₆.mem (at' S64 (a0 + o)) 4 :=
      fun o h => keep1 f₇ (.inl (by omega_using [h])) (by omega_using [hA, h64]) (by omega_using [hA, h64, h])
    have kw : ∀ (m : Mem) (v : BitVec 32) (d o : Nat), (o + 4 ≤ d ∨ d + 4 ≤ o) → d + 4 ≤ 40 → o + 4 ≤ 40 →
        bytesAt (m.writeW (at' S64 (a0 + d)) v) (at' S64 (a0 + o)) 4 = bytesAt m (at' S64 (a0 + o)) 4 :=
      fun m v d o h h₁ h₂ => keep1 (wframe _ _ _) (by omega_using [h]) (by omega_using [hA, h64, h₁])
        (by omega_using [hA, h64, h₂])
    rw [bytes16, Offset.add_add, Offset.add_add, Offset.add_add, show a0 + 16 + 4 = a0 + 20 by omega_using [],
      show a0 + 16 + 8 = a0 + 24 by omega_using [], show a0 + 16 + 12 = a0 + 28 by omega_using [],
      k7 _ (by omega_using []), k7 _ (by omega_using []), k7 _ (by omega_using []), k7 _ (by omega_using []), m₆,
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []),
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []),
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []), bytes_bswap, m₃,
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []),
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []), bytes_bswap, m₂,
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []), bytes_bswap, m₁, bytes_bswap,
      toNat_ofNat32 (by decide), toNat_ofNat32 (by decide), toNat_ofNat32 hX]
  · -- the message
    rw [ea _ (by omega_using [hA, hm]), hm, e4, ea _ (by rw [oSkSeed_eq]; omega_using [])] at c₇
    have kw : ∀ (m : Mem) (v : BitVec 32) (d : Nat), d + 4 ≤ 32 →
        bytesAt (m.writeW (at' S64 (a0 + d)) v) (at' S64 Layout.oSkSeed) n = bytesAt m (at' S64 Layout.oSkSeed) n :=
      fun m v d h => by
        rw [show at' S64 (a0 + d) = S64 + BitVec.ofNat 64 (a0 + d) from rfl]
        exact keep1 (wframe _ _ _) (.inl (by rw [oSkSeed_eq]; omega_using [hA', hn32, hA16])) (by omega_using [hA, h64, h])
          (by rw [oSkSeed_eq]; omega_using [hn32, h64])
    rw [c₇, m₆, kw _ _ _ (by omega_using []), m₃, kw _ _ _ (by omega_using []), m₂, kw _ _ _ (by omega_using []), m₁,
      kw _ _ _ (by omega_using [])]

/-! ## The capture's mask, and its words -/

/-- The mask of `x = y`, for `x, y < 2^31`: `0 - (((x ⊕ y) - 1) >> 31)`. -/
theorem mask_bv {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    (0 : BitVec 32) - ((BitVec.ofNat 32 x ^^^ BitVec.ofNat 32 y) - 1) >>> 31 =
      if x = y then BitVec.allOnes 32 else 0 := by
  by_cases h : x = y
  · subst h; rw [ite_eq_left rfl, BitVec.xor_self]; decide
  · rw [ite_eq_right h]
    have hlt : x ^^^ y < 2 ^ 31 := Nat.xor_lt_two_pow hx hy
    have hne : x ^^^ y ≠ 0 := fun e => h (Nat.eq_of_testBit_eq fun i => by
      have := congrArg (fun z => z.testBit i) e
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      revert this; cases x.testBit i <;> cases y.testBit i <;> simp)
    have hv : (BitVec.ofNat 32 x ^^^ BitVec.ofNat 32 y).toNat = x ^^^ y := by
      rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hx]),
        Nat.mod_eq_of_lt (by omega_using [hy])]
    have e : ((BitVec.ofNat 32 x ^^^ BitVec.ofNat 32 y) - 1) >>> 31 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, hv, show (1 : BitVec 32).toNat = 1 from rfl,
        Nat.shiftRight_eq_div_pow, show (0 : BitVec 32).toNat = 0 from rfl]
      omega_using [hlt, hne]
    rw [e]; rfl

/-- A byte of `(L & M) ⊕ G` for a mask `M` of all ones or none. -/
theorem byte_mask (L G : BitVec 32) (b : Bool) {i : Nat} (hi : i < 4) :
    ((L &&& (if b then BitVec.allOnes 32 else 0)) ^^^ G).extractLsb' (8 * i) 8 =
      if b then L.extractLsb' (8 * i) 8 ^^^ G.extractLsb' (8 * i) 8 else G.extractLsb' (8 * i) 8 := by
  cases b
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_and,
      show (0 : BitVec 32) = 0#32 from rfl, BitVec.getLsbD_zero, Bool.and_false, Bool.false_xor]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_and,
      BitVec.getLsbD_allOnes, hj, decide_true, Bool.true_and]
    rw [decide_eq_true (by omega_using [hi, hj] : 8 * i + j < 32), Bool.and_true]

/-- The words of the capture: `[edx + 4w] ⊕= [ebx + so + 4w] & ecx`, for
`ecx` a mask. -/
theorem xorw_wp {so W : Nat} {S Dg : BitVec 32} (b : Bool) {u : State} {is : List Instr} {Q : State → Prop}
    (hbx : u.gpr .ebx = S) (hdx : u.gpr .edx = Dg) (hcx : u.gpr .ecx = if b then BitVec.allOnes 32 else 0)
    (sfit : S.toNat + so + 4 * W ≤ 2 ^ 32) (dfit : Dg.toNat + 4 * W ≤ 2 ^ 32)
    (hin : ∀ i < W, InRegions (u.rd ++ u.wr) (addr S (so + 4 * i)) 4)
    (hout : ∀ i < W, InRegions u.wr (addr Dg (4 * i)) 4)
    (hd : Region.Disjoint ⟨addr Dg 0, 4 * W⟩ ⟨addr S so, 4 * W⟩)
    (k : ∀ u', (∀ r, r ≠ .eax → u'.gpr r = u.gpr r) → u'.rd = u.rd → u'.wr = u.wr →
      Frame [⟨addr Dg 0, 4 * W⟩] u.mem u'.mem →
      (∀ i < 4 * W, u'.mem (addr Dg 0 + BitVec.ofNat 64 i) = if b then
        u.mem (addr S so + BitVec.ofNat 64 i) ^^^ u.mem (addr Dg 0 + BitVec.ofNat 64 i)
        else u.mem (addr Dg 0 + BitVec.ofNat 64 i)) → WP isa (.block is) u' Q) :
    WP isa (.block ((List.range W).flatMap (fun w =>
      [.mov .eax (.mem (Impl.MlKem.X86.at_ .ebx (so + 4 * w))), .alu .and .eax (.reg .ecx),
        .alu .xor .eax (.mem (Impl.MlKem.X86.at_ .edx (4 * w))), .store (Impl.MlKem.X86.at_ .edx (4 * w)) .eax]) ++
      is)) u Q := by
  let P : Nat → State → Prop := fun i u' => (∀ r, r ≠ .eax → u'.gpr r = u.gpr r) ∧ u'.rd = u.rd ∧ u'.wr = u.wr ∧
    Frame [⟨addr Dg 0, 4 * i⟩] u.mem u'.mem ∧
    ∀ j < 4 * i, u'.mem (addr Dg 0 + BitVec.ofNat 64 j) = if b then
      u.mem (addr S so + BitVec.ofNat 64 j) ^^^ u.mem (addr Dg 0 + BitVec.ofNat 64 j)
      else u.mem (addr Dg 0 + BitVec.ofNat 64 j)
  have hw : 4 * W < 2 ^ 64 := by omega_using [dfit]
  refine flatMap_wp P W (fun i hi u₁ is₁ Q₁ ⟨g₁, r₁, w₁, f₁, b₁⟩ k₁ => ?_) u is Q
    ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun u' ⟨g, r, w', f, b'⟩ => k u' g r w' f b'
  have eS : addr S (so + 4 * i) = addr S so + BitVec.ofNat 64 (4 * i) := addr_add (by omega_using [sfit, hi])
  have eD : addr Dg (4 * i) = addr Dg 0 + BitVec.ofNat 64 (4 * i) := by
    have := addr_add (X := Dg) (d := 0) (e := 4 * i) (by omega_using [dfit, hi]); simpa using this
  have kD : ∀ j < 4 * W, 4 * i ≤ j → u₁.mem (addr Dg 0 + BitVec.ofNat 64 j) = u.mem (addr Dg 0 + BitVec.ofNat 64 j) :=
    fun j hj h4 => f₁ _ fun r hr hc => by
      simp only [List.mem_singleton] at hr; subst hr
      simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt (by omega_using [hw, hj])] at hc; omega_using [hc, h4]
  have kS : ∀ j < 4 * W, u₁.mem (addr S so + BitVec.ofNat 64 j) = u.mem (addr S so + BitVec.ofNat 64 j) :=
    fun j hj => f₁ _ fun r hr hc => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hd _ ((Region.sub_prefix (by omega_using [hi])) _ hc)
        (by simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega_using [hw, hj])]; omega_using [hj])
  simp only [List.cons_append]
  refine wp_ldm (b := .ebx) (by rw [g₁ _ (by decide), hbx]) (by rw [r₁, w₁]; exact hin i hi) fun u₂ e₂ =>
    wp_and fun u₃ e₃ => wp_xorm (b := .edx) (by rw [e₃.other _ (by decide), e₂.other _ (by decide), g₁ _ (by decide), hdx])
      (by rw [e₃.rd, e₃.wr, e₂.rd, e₂.wr, r₁, w₁]; exact inR_app (hout i hi)) fun u₄ e₄ =>
    wp_stm (b := .edx) (by rw [e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide), g₁ _ (by decide), hdx])
      (by rw [e₄.wr, e₃.wr, e₂.wr, w₁]; exact hout i hi) fun u₅ e₅ => k₁ u₅ ?_
  have hv : u₄.gpr .eax = (u₁.mem.readW (addr S so + BitVec.ofNat 64 (4 * i)) 32 &&&
      (if b then BitVec.allOnes 32 else 0)) ^^^ u₁.mem.readW (addr Dg 0 + BitVec.ofNat 64 (4 * i)) 32 := by
    rw [e₄.gpr, e₃.gpr, e₂.gpr, e₃.mem, e₂.mem, e₂.other _ (by decide), g₁ _ (by decide), hcx, eS, eD]
  have m₅ : u₅.mem = u₁.mem.writeW (addr Dg 0 + BitVec.ofNat 64 (4 * i)) (u₄.gpr .eax) := by
    rw [e₅.mem, e₄.mem, e₃.mem, e₂.mem, eD]
  refine ⟨fun r hr => by rw [e₅.gpr, e₄.other _ hr, e₃.other _ hr, e₂.other _ hr, g₁ _ hr], by rw [e₅.rd, e₄.rd, e₃.rd, e₂.rd, r₁],
    by rw [e₅.wr, e₄.wr, e₃.wr, e₂.wr, w₁], ?_, fun j hj => ?_⟩
  · rw [m₅]
    refine (f₁.sub fun r hr => ?_).writeW (List.mem_singleton_self _) _ ?_
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_using [])⟩
    · exact Offset.contains_base _ (by omega_using []) (by omega_using [hw, hi])
  · rw [m₅]
    by_cases hj' : j < 4 * i
    · rw [wW_ne _ _ _ (.inl hj') (by omega_using [hw, hi]) (by omega_using [hw, hj, hi])]
      exact b₁ j hj'
    · have e : addr Dg 0 + BitVec.ofNat 64 j = addr Dg 0 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (j - 4 * i) := by
        rw [Offset.add_add]; congr 2; omega_using [hj']
      have e' : addr S so + BitVec.ofNat 64 j = addr S so + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (j - 4 * i) := by
        rw [Offset.add_add]; congr 2; omega_using [hj']
      have hj4 : j - 4 * i < 4 := by omega_using [hj, hj']
      rw [e, wW_at _ _ _ hj4, hv, show 8 * (j - 4 * i) = 8 * (j - 4 * i) from rfl, byte_mask _ _ _ hj4,
        ← Mem.readW_byte _ _ hj4, ← Mem.readW_byte _ _ hj4, ← e, ← e', kS j (by omega_using [hj, hi]),
        kD j (by omega_using [hj, hi]) (by omega_using [hj'])]

end VG.Proof.SlhDsa.X86.ForsS
