module

-- separate module: the prologue of key generation, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenBase
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): the prologue of key generation

The blocks of `keygen`'s body before its call of `xmssTree`, with `scratch`
in `ebx`: `SK.seed`, `SK.prf` and `PK.seed` copied from `seeds` (`esi`) to
`oKeys` (`keys_ok`), `PK.seed` in every lane (`seed_ok`), and the address
of the top layer's tree in every lane (`tree_ok`), from the tree's index 0
in variables 0 and 1 of frame 3.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.KeyGen

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout copyWords setField setFieldR setFieldM at_)
open VG.Impl.SlhDsa.X86.Shake (seedLanes treeLanes)

theorem eK : Layout.oKeys = 3168 := rfl
theorem eA : Layout.oA = 3296 := rfl
theorem eP : Layout.oPkSeed = 3232 := rfl
theorem eT : Layout.oSigTmp = 32160 := rfl
theorem eM : Layout.oMsg = 30496 := rfl
theorem eR : Layout.oPkRoot = 3264 := rfl
theorem eL : scratchLen = 65536 := rfl
theorem laneA_eq (k : Nat) : Layout.laneA k = 3296 + 128 * k := rfl
theorem laneB_eq (k : Nat) : Layout.laneB k = 3808 + 2208 * k := rfl
theorem v0_eq : Layout.oVar 3 0 = 2784 := rfl
theorem v1_eq : Layout.oVar 3 1 = 2792 := rfl

/-! ## The keys -/

/-- The `n` bytes at `X + n·c` (`c < 3`: `SK.seed`, `SK.prf`, `PK.seed`)
copied to `oKeys + 32 c`. -/
def KeysI (n : Nat) (s : State) (S X : Addr) (c : Nat) (t : State) : Prop :=
  (∀ g, g ≠ .eax → t.gpr g = s.gpr g) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
    (∀ c' < c, bytesAt t.mem (at' S (Layout.oKeys + 32 * c')) n = bytesAt s.mem (X + BitVec.ofNat 64 (n * c')) n) ∧
    Frame [⟨at' S Layout.oKeys, 96⟩] s.mem t.mem

theorem keys_ok {n : Nat} (hn : n ≤ 32) (h4 : 4 * (n / 4) = n) {s : State} {S X : BitVec 32}
    (fit : S.toNat + scratchLen ≤ 2 ^ 32) (hb : s.gpr .ebx = S) (hx : s.gpr .esi = X)
    (hw : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ s.wr) (hr : (⟨X.setWidth 64, 3 * n⟩ : Region) ∈ s.rd)
    (hXf : X.toNat + 3 * n ≤ 2 ^ 32) (hdis : Region.Disjoint ⟨X.setWidth 64, 3 * n⟩ ⟨S.setWidth 64, scratchLen⟩) :
    WP isa (.block ((List.range 3).flatMap fun c => copyWords .ebx (Layout.oKeys + 32 * c) .esi (n * c) (n / 4))) s
      (KeysI n s (S.setWidth 64) (X.setWidth 64) 3) := by
  refine wp_flatMap (P := KeysI n s (S.setWidth 64) (X.setWidth 64)) 3
    ⟨fun _ _ => rfl, rfl, rfl, fun _ h => absurd h (by omega), Frame.refl _ _⟩ fun c hc t ⟨hg, rd, w, kc, f⟩ => ?_
  have hbt : t.gpr .ebx = S := by rw [hg _ (by decide), hb]
  have hxt : t.gpr .esi = X := by rw [hg _ (by decide), hx]
  have hc2 := Nat.mul_le_mul_left n (show c ≤ 2 by omega)
  have hX : ∀ {o l : Nat}, o + l ≤ 3 * n →
      Region.Disjoint ⟨X.setWidth 64 + BitVec.ofNat 64 o, l⟩ ⟨at' (S.setWidth 64) Layout.oKeys, 96⟩ :=
    fun {o l} h => (hdis.sub_left (Offset.sub_base _ (by omega))).sub_right (sub_scr _ (by rw [eK, eL]; omega))
  refine WP.mono (Wots4.copyWords_ok (s := t) (t := .ebx) (src := .esi) (by decide) (by decide) hbt hxt
    (d₂ := Layout.oKeys + 32 * c) (d₁ := n * c) (w := n / 4) (D := at' (S.setWidth 64) (Layout.oKeys + 32 * c))
    (A := X.setWidth 64 + BitVec.ofNat 64 (n * c))
    (fun j hj => by rw [addr_scr fit (by rw [eK, eL]; omega), Offset.add_add])
    (fun j hj => by rw [addr, Proof.MlKem.X86.ea_off (by omega), Offset.add_add])
    (fun j hj => by rw [w, Offset.add_add]; exact in_scr hw (by rw [eK, eL]; omega))
    (fun j hj => by
      rw [rd, Offset.add_add]
      exact ⟨_, List.mem_append_left _ hr, Offset.contains_base _ (by omega) (by omega)⟩)
    (by
      rw [h4]
      exact (hX (o := n * c) (l := n) (by omega)).symm.sub_left (Offset.sub _ (by omega) (by omega)))
    (by omega)) fun u cp => ?_
  rw [h4] at cp
  have hcs : bytesAt u.mem (at' (S.setWidth 64) (Layout.oKeys + 32 * c)) n =
      bytesAt s.mem (X.setWidth 64 + BitVec.ofNat 64 (n * c)) n := by
    rw [bytesAt_eq_of (m' := t.mem) (b := X.setWidth 64 + BitVec.ofNat 64 (n * c)) fun q hq => cp.bytes q hq]
    exact Proof.MlKem.bytesAt_frame f (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hX (by omega)) (by omega)
  refine ⟨fun g h => by rw [cp.gpr _ h, hg _ h], by rw [cp.rd, rd], by rw [cp.wr, w], fun c' hc' => ?_, ?_⟩
  · by_cases e : c' = c
    · subst e; exact hcs
    · rw [Proof.MlKem.bytesAt_frame cp.frame (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr _ (by omega) (by rw [eK, eL]; omega) (by rw [eK, eL]; omega)) (by omega)]
      exact kc c' (by omega)
  · exact f.trans (cp.frame.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega) (by omega)⟩)

/-! ## `PK.seed` in the lanes -/

/-- The lanes, from `oA` to `oN`. -/
abbrev lanesR (S : Addr) : Region := ⟨at' S Layout.oA, 9344⟩

/-- After `k` pairs of copies of `seedLanes`: `PK.seed` in the lanes `A` and `B` below `k`. -/
def SeedI (n : Nat) (s : State) (S : Addr) (k : Nat) (t : State) : Prop :=
  (∀ g, g ≠ .eax → t.gpr g = s.gpr g) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
    (∀ k' < k, bytesAt t.mem (at' S (Layout.laneA k')) n = bytesAt s.mem (at' S Layout.oPkSeed) n ∧
      bytesAt t.mem (at' S (Layout.laneB k')) n = bytesAt s.mem (at' S Layout.oPkSeed) n) ∧
    Frame [lanesR S] s.mem t.mem

theorem seed_ok {p : Params} (hn : p.n ≤ 32) (h4 : 4 * (p.n / 4) = p.n) {s : State} {S : BitVec 32}
    (fit : S.toNat + scratchLen ≤ 2 ^ 32) (hb : s.gpr .ebx = S) (hw : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ s.wr) :
    WP isa (.block (seedLanes p)) s (SeedI p.n s (S.setWidth 64) 4) := by
  refine wp_flatMap (P := SeedI p.n s (S.setWidth 64)) 4
    ⟨fun _ _ => rfl, rfl, rfl, fun _ h => absurd h (by omega), Frame.refl _ _⟩ fun k hk t ⟨hg, rd, w, sd, f⟩ => ?_
  have hbt : t.gpr .ebx = S := by rw [hg _ (by decide), hb]
  have hpk : bytesAt t.mem (at' (S.setWidth 64) Layout.oPkSeed) p.n =
      bytesAt s.mem (at' (S.setWidth 64) Layout.oPkSeed) p.n :=
    Proof.MlKem.bytesAt_frame f (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr _ (by rw [eP, eA]; omega) (by rw [eP, eL]; omega) (by rw [eA, eL]; omega)) (by omega)
  have hsub : ∀ {o : Nat}, Layout.oA ≤ o → o + p.n ≤ 12640 →
      Region.Sub ⟨at' (S.setWidth 64) o, p.n⟩ (lanesR (S.setWidth 64)) :=
    fun {o} h₁ h₂ => Offset.sub _ (by omega) (by rw [eA] at *; omega)
  refine WP.block_append (WP.mono (copyS_ok fit hbt (by rw [w]; exact hw) (d₁ := Layout.oPkSeed)
    (d₂ := Layout.laneA k) (w := p.n / 4) (by rw [eP, eL]; omega) (by rw [laneA_eq, eL]; omega)
    (by rw [eP, laneA_eq]; omega)) fun u cu => ?_)
  obtain ⟨gu, ru, wu, bu, fu⟩ := cu
  have hbu : u.gpr .ebx = S := by rw [gu _ (by decide), hbt]
  rw [h4] at bu fu
  refine WP.mono (copyS_ok fit hbu (by rw [wu, w]; exact hw) (d₁ := Layout.oPkSeed) (d₂ := Layout.laneB k)
    (w := p.n / 4) (by rw [eP, eL]; omega) (by rw [laneB_eq, eL]; omega) (by rw [eP, laneB_eq]; omega))
    fun v cv => ?_
  obtain ⟨gv, rv, wv, bv, fv⟩ := cv
  rw [h4] at bv fv
  have dAB : Region.Disjoint ⟨at' (S.setWidth 64) (Layout.laneB k), p.n⟩ ⟨at' (S.setWidth 64) (Layout.laneA k), p.n⟩ :=
    disj_scr _ (by rw [laneA_eq, laneB_eq]; omega) (by rw [laneB_eq, eL]; omega) (by rw [laneA_eq, eL]; omega)
  have hpku : bytesAt u.mem (at' (S.setWidth 64) Layout.oPkSeed) p.n =
      bytesAt t.mem (at' (S.setWidth 64) Layout.oPkSeed) p.n :=
    Proof.MlKem.bytesAt_frame fu (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr _ (by rw [eP, laneA_eq]; omega) (by rw [eP, eL]; omega) (by rw [laneA_eq, eL]; omega)) (by omega)
  refine ⟨fun g h => by rw [gv _ h, gu _ h, hg _ h], by rw [rv, ru, rd], by rw [wv, wu, w], fun k' hk' => ?_, ?_⟩
  · by_cases e : k' = k
    · subst e
      refine ⟨?_, by rw [bv, hpku, hpk]⟩
      rw [Proof.MlKem.bytesAt_frame fv (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact dAB.symm) (by omega), bu, hpk]
    · have ⟨ha, hb'⟩ := sd k' (by omega)
      have dA : ∀ {o : Nat}, o = Layout.laneA k ∨ o = Layout.laneB k →
          Region.Disjoint ⟨at' (S.setWidth 64) (Layout.laneA k'), p.n⟩ ⟨at' (S.setWidth 64) o, p.n⟩ :=
        fun {o} ho => by
          rcases ho with rfl | rfl
          · exact disj_scr _ (by rw [laneA_eq, laneA_eq]; omega) (by rw [laneA_eq, eL]; omega)
              (by rw [laneA_eq, eL]; omega)
          · exact disj_scr _ (by rw [laneA_eq, laneB_eq]; omega) (by rw [laneA_eq, eL]; omega)
              (by rw [laneB_eq, eL]; omega)
      have dB : ∀ {o : Nat}, o = Layout.laneA k ∨ o = Layout.laneB k →
          Region.Disjoint ⟨at' (S.setWidth 64) (Layout.laneB k'), p.n⟩ ⟨at' (S.setWidth 64) o, p.n⟩ :=
        fun {o} ho => by
          rcases ho with rfl | rfl
          · exact disj_scr _ (by rw [laneB_eq, laneA_eq]; omega) (by rw [laneB_eq, eL]; omega)
              (by rw [laneA_eq, eL]; omega)
          · exact disj_scr _ (by rw [laneB_eq, laneB_eq]; omega) (by rw [laneB_eq, eL]; omega)
              (by rw [laneB_eq, eL]; omega)
      refine ⟨?_, ?_⟩
      · rw [Proof.MlKem.bytesAt_frame fv (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr; exact dA (.inr rfl)) (by omega),
          Proof.MlKem.bytesAt_frame fu (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr; exact dA (.inl rfl)) (by omega), ha]
      · rw [Proof.MlKem.bytesAt_frame fv (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr; exact dB (.inr rfl)) (by omega),
          Proof.MlKem.bytesAt_frame fu (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr; exact dB (.inl rfl)) (by omega), hb']
  · refine f.trans ((fu.sub fun r hr => ?_).trans (fv.sub fun r hr => ?_)) <;>
      simp only [List.mem_singleton] at hr <;> subst hr
    · exact ⟨_, List.mem_singleton_self _, hsub (by rw [laneA_eq, eA]; omega) (by rw [laneA_eq]; omega)⟩
    · exact ⟨_, List.mem_singleton_self _, hsub (by rw [laneB_eq, eA]; omega) (by rw [laneB_eq]; omega)⟩

/-! ## The addresses of the lanes -/

/-- Lane `k` of `A` (`b = 0`) or `B`. -/
abbrev lane (k b : Nat) : Nat := if b = 0 then Layout.laneA k else Layout.laneB k

theorem lane_lt {k b : Nat} (hk : k < 4) : lane k b + 48 ≤ 12640 ∧ Layout.oA ≤ lane k b := by
  simp only [lane, laneA_eq, laneB_eq, eA]; split <;> omega

/-- Two lanes' addresses of `n ≤ 32`, 16 bytes each, are disjoint. -/
theorem lane_disj {n k b k' b' : Nat} (hn : n ≤ 32) (hk : k < 4) (hk' : k' < 4) (hb : b < 2) (hb' : b' < 2)
    (h : k ≠ k' ∨ b ≠ b') {S : Addr} {i j l l' : Nat} (hi : i + l ≤ 16) (hj : j + l' ≤ 16) :
    Region.Disjoint ⟨at' S (lane k b + n + i), l⟩ ⟨at' S (lane k' b' + n + j), l'⟩ := by
  have h1 := lane_lt (b := b) hk
  have h2 := lane_lt (b := b') hk'
  refine disj_scr S ?_ (by rw [eL]; omega) (by rw [eL]; omega)
  simp only [lane, laneA_eq, laneB_eq] at h1 h2 ⊢
  split <;> split <;> omega

/-- A lane's `PK.seed` and a lane's address are disjoint. -/
theorem seed_adrs_disj {n k b k' b' : Nat} (hn : n ≤ 32) (hk : k < 4) (hk' : k' < 4) {S : Addr} :
    Region.Disjoint ⟨at' S (lane k' b'), n⟩ ⟨at' S (lane k b + n), 16⟩ := by
  have h1 := lane_lt (b := b) hk
  have h2 := lane_lt (b := b') hk'
  refine disj_scr S ?_ (by rw [eL]; omega) (by rw [eL]; omega)
  simp only [lane, laneA_eq, laneB_eq] at h1 h2 ⊢
  split <;> split <;> omega

theorem layerTree_eq (L : Nat) :
    Proof.SlhDsa.layerTree L 0 = toByte L 4 ++ (toByte 0 4 ++ (toByte 0 4 ++ toByte 0 4)) := by
  simp only [Proof.SlhDsa.layerTree]
  congr 1

/-- The address of one lane: `setFieldR`, `setField` and two `setFieldM`. -/
abbrev item (p : Params) (k b : Nat) : List Instr :=
  setFieldR .ebx (lane k b + p.n) .esi ++ (setField .ebx (lane k b + p.n + 4) 0 ++
    (setFieldM .ebx (lane k b + p.n + 8) .ebx (Layout.oVar 3 1) ++
      setFieldM .ebx (lane k b + p.n + 12) .ebx (Layout.oVar 3 0)))

theorem treeLanes_eq (p : Params) :
    treeLanes p .esi = (List.range 4).flatMap fun k => (List.range 2).flatMap fun b => item p k b := rfl

/-- After `j` of the eight addresses of `treeLanes`. -/
def TreeI (n L : Nat) (s : State) (S : Addr) (j : Nat) (t : State) : Prop :=
  (∀ g, g ≠ .eax → t.gpr g = s.gpr g) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
    (∀ k < 4, ∀ b < 2, 2 * k + b < j → bytesAt t.mem (at' S (lane k b + n)) 16 = Proof.SlhDsa.layerTree L 0) ∧
    (∀ k < 4, ∀ b < 2, bytesAt t.mem (at' S (lane k b)) n = bytesAt s.mem (at' S (lane k b)) n) ∧
    Frame [lanesR S] s.mem t.mem

theorem item_ok {p : Params} (hn : p.n ≤ 32) {L : Nat} {s : State} {S : BitVec 32}
    (fit : S.toNat + scratchLen ≤ 2 ^ 32) (hb : s.gpr .ebx = S) (hw : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ s.wr)
    (hsi : (s.gpr .esi).toNat = L) (hv0 : s.mem.readW (at' (S.setWidth 64) (Layout.oVar 3 0)) 32 = 0)
    (hv1 : s.mem.readW (at' (S.setWidth 64) (Layout.oVar 3 1)) 32 = 0)
    {k b : Nat} (hk : k < 4) (hb2 : b < 2) {t : State} (ht : TreeI p.n L s (S.setWidth 64) (2 * k + b) t) :
    WP isa (.block (item p k b)) t (TreeI p.n L s (S.setWidth 64) (2 * k + b + 1)) := by
  obtain ⟨hg, rd, w, ad, sd, f⟩ := ht
  have hl := lane_lt (b := b) hk
  have hA := eA
  have hbt : t.gpr .ebx = S := by rw [hg _ (by decide), hb]
  have hwt : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ t.wr := by rw [w]; exact hw
  have a0 : addr S (lane k b + p.n) = at' (S.setWidth 64) (lane k b + p.n) := addr_scr fit (by rw [eL]; omega)
  have a4 : addr S (lane k b + p.n + 4) = at' (S.setWidth 64) (lane k b + p.n + 4) :=
    addr_scr fit (by rw [eL]; omega)
  have a8 : addr S (lane k b + p.n + 8) = at' (S.setWidth 64) (lane k b + p.n + 8) :=
    addr_scr fit (by rw [eL]; omega)
  have a12 : addr S (lane k b + p.n + 12) = at' (S.setWidth 64) (lane k b + p.n + 12) :=
    addr_scr fit (by rw [eL]; omega)
  have av0 : addr S (Layout.oVar 3 0) = at' (S.setWidth 64) (Layout.oVar 3 0) := addr_scr fit (by rw [v0_eq, eL]; omega)
  have av1 : addr S (Layout.oVar 3 1) = at' (S.setWidth 64) (Layout.oVar 3 1) := addr_scr fit (by rw [v1_eq, eL]; omega)
  -- the variables, outside the lanes and the fields
  have dv : ∀ {i o : Nat}, i < 2 → Layout.oA ≤ o → o + 4 ≤ 12640 →
      Region.Disjoint ⟨at' (S.setWidth 64) (Layout.oVar 3 i), 4⟩ ⟨at' (S.setWidth 64) o, 4⟩ := fun {i o} hi h₁ h₂ => by
    have : Layout.oVar 3 i = 2784 + 8 * i := rfl
    exact disj_scr _ (by rw [this, eA] at *; omega) (by rw [this, eL]; omega) (by rw [eL]; omega)
  have dvL : ∀ {i : Nat}, i < 2 → ∀ r ∈ [lanesR (S.setWidth 64)],
      Region.Disjoint ⟨at' (S.setWidth 64) (Layout.oVar 3 i), 4⟩ r := fun {i} hi r hr => by
    have : Layout.oVar 3 i = 2784 + 8 * i := rfl
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr _ (by rw [this, eA]; omega) (by rw [this, eL]; omega) (by rw [eA, eL]; omega)
  have hvt0 : t.mem.readW (at' (S.setWidth 64) (Layout.oVar 3 0)) 32 = 0 := by
    rw [f.readW (Region.contains_self _ _) (dvL (by decide)) (by decide), hv0]
  have hvt1 : t.mem.readW (at' (S.setWidth 64) (Layout.oVar 3 1)) 32 = 0 := by
    rw [f.readW (Region.contains_self _ _) (dvL (by decide)) (by decide), hv1]
  refine Wots4.setFieldR_ok (by decide) hbt (by rw [a0]; exact in_scr hwt (by rw [eL]; omega)) fun u₁ p₁ => ?_
  rw [a0, hg _ (by decide), hsi] at p₁
  refine Wots4.setField_ok (by decide) (by rw [p₁.gpr _ (by decide), hbt]) (by decide)
    (by rw [p₁.wr, a4]; exact in_scr hwt (by rw [eL]; omega)) fun u₂ p₂ => ?_
  rw [a4] at p₂
  have g₂ : ∀ r, r ≠ .eax → u₂.gpr r = t.gpr r := fun r h => by rw [p₂.gpr _ h, p₁.gpr _ h]
  have hv₂ : ∀ {i : Nat}, i < 2 → u₂.mem.readW (at' (S.setWidth 64) (Layout.oVar 3 i)) 32 =
      t.mem.readW (at' (S.setWidth 64) (Layout.oVar 3 i)) 32 := fun {i} hi => by
    rw [p₂.frame.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dv hi (by omega) (by omega)) (by decide),
      p₁.frame.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dv hi (by omega) (by omega)) (by decide)]
  refine setFieldM_ok (by decide) (by rw [g₂ _ (by decide), hbt]) (by rw [g₂ _ (by decide), hbt])
    (by rw [p₂.wr, p₁.wr, a8]; exact in_scr hwt (by rw [eL]; omega))
    (by rw [p₂.rd, p₁.rd, p₂.wr, p₁.wr, av1]; exact inRW (in_scr hwt (by rw [v1_eq, eL]; omega))) fun u₃ p₃ => ?_
  rw [a8, av1, hv₂ (by decide), hvt1] at p₃
  have g₃ : ∀ r, r ≠ .eax → u₃.gpr r = t.gpr r := fun r h => by rw [p₃.gpr _ h, g₂ _ h]
  have hv₃ : u₃.mem.readW (at' (S.setWidth 64) (Layout.oVar 3 0)) 32 = 0 := by
    rw [p₃.frame.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact dv (by decide) (by omega) (by omega)) (by decide),
      hv₂ (by decide), hvt0]
  rw [← List.append_nil (setFieldM .ebx (lane k b + p.n + 12) .ebx (Layout.oVar 3 0))]
  refine setFieldM_ok (by decide) (by rw [g₃ _ (by decide), hbt]) (by rw [g₃ _ (by decide), hbt])
    (by rw [p₃.wr, p₂.wr, p₁.wr, a12]; exact in_scr hwt (by rw [eL]; omega))
    (by rw [p₃.rd, p₂.rd, p₁.rd, p₃.wr, p₂.wr, p₁.wr, av0]; exact inRW (in_scr hwt (by rw [v0_eq, eL]; omega)))
    fun u₄ p₄ => WP.block_nil ?_
  rw [a12, av0, hv₃] at p₄
  -- the four fields
  have dd : ∀ {i j : Nat}, i + 4 ≤ j ∨ j + 4 ≤ i → i + 4 ≤ 16 → j + 4 ≤ 16 →
      ∀ r ∈ [(⟨at' (S.setWidth 64) (lane k b + p.n + j), 4⟩ : Region)],
        Region.Disjoint ⟨at' (S.setWidth 64) (lane k b + p.n + i), 4⟩ r := fun {i j} h hi hj r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr _ (by omega) (by rw [eL]; omega) (by rw [eL]; omega)
  have e₄ : bytesAt u₄.mem (at' (S.setWidth 64) (lane k b + p.n + 12)) 4 = toByte 0 4 := by
    rw [p₄.bytes]; rfl
  have e₃ : bytesAt u₄.mem (at' (S.setWidth 64) (lane k b + p.n + 8)) 4 = toByte 0 4 := by
    rw [Proof.MlKem.bytesAt_frame p₄.frame (dd (by omega) (by omega) (by omega)) (by decide), p₃.bytes]; rfl
  have e₂ : bytesAt u₄.mem (at' (S.setWidth 64) (lane k b + p.n + 4)) 4 = toByte 0 4 := by
    rw [Proof.MlKem.bytesAt_frame p₄.frame (dd (by omega) (by omega) (by omega)) (by decide),
      Proof.MlKem.bytesAt_frame p₃.frame (dd (by omega) (by omega) (by omega)) (by decide), p₂.bytes]
  have e₁ : bytesAt u₄.mem (at' (S.setWidth 64) (lane k b + p.n)) 4 = toByte L 4 := by
    have h12 := dd (i := 0) (j := 12) (by omega) (by omega) (by omega)
    have h8 := dd (i := 0) (j := 8) (by omega) (by omega) (by omega)
    have h4' := dd (i := 0) (j := 4) (by omega) (by omega) (by omega)
    simp only [Nat.add_zero] at h12 h8 h4'
    rw [Proof.MlKem.bytesAt_frame p₄.frame h12 (by decide), Proof.MlKem.bytesAt_frame p₃.frame h8 (by decide),
      Proof.MlKem.bytesAt_frame p₂.frame h4' (by decide), p₁.bytes]
  have hF : Frame [⟨at' (S.setWidth 64) (lane k b + p.n), 16⟩] t.mem u₄.mem := by
    have hs : ∀ {i : Nat}, i + 4 ≤ 16 → ∀ r ∈ [(⟨at' (S.setWidth 64) (lane k b + p.n + i), 4⟩ : Region)],
        ∃ r' ∈ [(⟨at' (S.setWidth 64) (lane k b + p.n), 16⟩ : Region)], Region.Sub r r' := fun {i} h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega) (by omega)⟩
    have h0 := hs (i := 0) (by omega)
    simp only [Nat.add_zero] at h0
    exact (((p₁.frame.sub h0).trans (p₂.frame.sub (hs (by omega)))).trans (p₃.frame.sub (hs (by omega)))).trans
      (p₄.frame.sub (hs (by omega)))
  refine ⟨fun g h => by rw [p₄.gpr _ h, g₃ _ h, hg _ h], by rw [p₄.rd, p₃.rd, p₂.rd, p₁.rd, rd],
    by rw [p₄.wr, p₃.wr, p₂.wr, p₁.wr, w], fun k' hk' b' hb' hj => ?_, fun k' hk' b' hb' => ?_, ?_⟩
  · by_cases e : k' = k ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := e
      rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, bytesAt_split, bytesAt_split, bytesAt_split, layerTree_eq,
        show lane k' b' + p.n + 4 + 4 = lane k' b' + p.n + 8 by omega,
        show lane k' b' + p.n + 8 + 4 = lane k' b' + p.n + 12 by omega, e₁, e₂, e₃, e₄]
    · rw [Proof.MlKem.bytesAt_frame hF (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        have := lane_disj (S := S.setWidth 64) (i := 0) (j := 0) (l := 16) (l' := 16) hn hk' hk hb' hb2
          (by omega) (by omega) (by omega)
        simpa using this) (by omega)]
      exact ad k' hk' b' hb' (by omega)
  · rw [Proof.MlKem.bytesAt_frame hF (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact seed_adrs_disj hn hk hk') (by omega)]
    exact sd k' hk' b' hb'
  · exact f.trans (hF.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega) (by omega)⟩)

theorem tree_ok {p : Params} (hn : p.n ≤ 32) {L : Nat} {s : State} {S : BitVec 32}
    (fit : S.toNat + scratchLen ≤ 2 ^ 32) (hb : s.gpr .ebx = S) (hw : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ s.wr)
    (hsi : (s.gpr .esi).toNat = L) (hv0 : s.mem.readW (at' (S.setWidth 64) (Layout.oVar 3 0)) 32 = 0)
    (hv1 : s.mem.readW (at' (S.setWidth 64) (Layout.oVar 3 1)) 32 = 0) :
    WP isa (.block (treeLanes p .esi)) s (TreeI p.n L s (S.setWidth 64) 8) := by
  rw [treeLanes_eq]
  refine wp_flatMap (P := fun k => TreeI p.n L s (S.setWidth 64) (2 * k)) 4
    ⟨fun _ _ => rfl, rfl, rfl, fun _ _ _ _ h => absurd h (by omega), fun _ _ _ _ => rfl, Frame.refl _ _⟩
    fun k hk t ht => ?_
  exact wp_flatMap (P := fun b => TreeI p.n L s (S.setWidth 64) (2 * k + b)) 2 ht fun b hb2 t' ht' =>
    item_ok hn fit hb hw hsi hv0 hv1 hk hb2 ht'

end VG.Proof.SlhDsa.X86.KeyGen
