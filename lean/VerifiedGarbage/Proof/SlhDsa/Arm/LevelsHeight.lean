module

public import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsGroup
public import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsScan
public import VerifiedGarbage.Proof.SlhDsa.LevelsSpec
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

-- separate module: the heights, apart from the whole function (`LevelsMain`), to keep each build short.

/-!
# SLH-DSA on ARMv7: `levels`, the heights

As on AArch64 (`Proof/SlhDsa/AArch64/LevelsHeight.lean`): the loop of the
groups of a height (`level_ok`): the nodes of height `z + 1` from those of
height `z` (`step`), written over the first of them; a height
(`height_ok`): the scan, the halving, the groups and the next height.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Levels

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm
open VG.Proof.SlhDsa.X86_64.Levels (step getD_step length_step upNodes_succ length_upNodes)

variable {p : Params} {σ : State} {S AU : BitVec 32} {c h z₀ : Nat} {pkSeed a16 : List Byte}

/-- `H`, as the family's tweakable hash of `PK.seed ‖ ADRS ‖ M`. -/
theorem H_th (hz : NFam p) {pk : List Byte} {a : Adrs} (M : List Byte) (hpk : pk.length = p.n) (ha : a.length = 32) :
    H p pk a M = (famOf p).th pk (pk ++ a ++ M) p.n :=
  (hz.fok.tw.H _ _ _ hpk ha).symm

theorem nodeAdrs_fld (h16 : a16.length = 16) (ty kp z j : Nat) :
    nodeAdrs a16 ty kp z j = VG.Proof.SlhDsa.fld a16 ty kp z j := by
  rw [nodeAdrs, VG.Proof.SlhDsa.treeAdrs_eq, VG.Proof.SlhDsa.setTypeAndClear_fld h16,
    VG.Proof.SlhDsa.setKeyPairAddress_fld h16, VG.Proof.SlhDsa.setTreeHeight_fld h16,
    VG.Proof.SlhDsa.setTreeIndex_fld h16]

theorem env_a16 {m : Mem} (henv : Env p m S pkSeed a16) : a16.length = 16 := by
  rw [← henv.adrsA 0 (by decide), bytesAt_length]

theorem env_pk {m : Mem} (henv : Env p m S pkSeed a16) : pkSeed.length = p.n := by
  rw [← henv.seedA 0 (by decide), bytesAt_length]

/-- What a height's groups may change. -/
abbrev lvF (p : Params) (S : BitVec 32) (c : Nat) : List Region :=
  (List.range 4).map (lR p S) ++ t4ch p S ++ [⟨at' S Layout.oN, (c + 8) * p.n⟩]

/-- Before group `j` of height `z + 1`, from the state `t₀` at the level's start. -/
structure LvI (hE : Entry p σ S AU c h z₀ pkSeed a16) (t₀ : State) (L : List (List Byte)) (z P j : Nat)
    (u : State) : Prop where
  base : Base hE u
  keep : ∀ g ∈ [Reg.r6, .r7, .r8, .r10, .r11], u.gpr g = t₀.gpr g
  r9 : u.gpr .r9 = BitVec.ofNat 32 j
  v5 : V5 S u.mem (baseA σ S / 2 ^ (z + 1))
  new : ∀ i < j, i < P → bytesAt u.mem (at' S (Layout.oN + i * p.n)) p.n =
    (step p pkSeed a16 (tyA σ S) (kpA σ S) (baseA σ S) z L).getD i []
  old : ∀ i, 2 * j ≤ i → i < 2 * P → bytesAt u.mem (at' S (Layout.oN + i * p.n)) p.n = L.getD i []
  fr : Frame (lvF p S c) t₀.mem u.mem

theorem bytesAt_two (m : Mem) (S : BitVec 32) (o n : Nat) :
    bytesAt m (at' S o) (2 * n) = bytesAt m (at' S o) n ++ bytesAt m (at' S (o + n)) n := by
  rw [Nat.two_mul, bytesAt_split]

/-- What a height's groups start from: the state `t₀` after the scan and the halving. -/
structure LvStart (hE : Entry p σ S AU c h z₀ pkSeed a16) (t₀ : State) (L : List (List Byte)) (z P : Nat) :
    Prop where
  base : Base hE t₀
  r7 : t₀.gpr .r7 = BitVec.ofNat 32 z
  z14 : z < 14
  v5 : V5 S t₀.mem (baseA σ S / 2 ^ (z + 1))
  r9 : t₀.gpr .r9 = BitVec.ofNat 32 0
  r8 : t₀.gpr .r8 = BitVec.ofNat 32 P
  P1 : 1 ≤ P
  Pc : 2 * P ≤ c
  len : L.length = 2 * P
  nodes : ∀ i < 2 * P, bytesAt t₀.mem (at' S (Layout.oN + i * p.n)) p.n = L.getD i []

theorem LvStart.lvi0 {hE : Entry p σ S AU c h z₀ pkSeed a16} {t₀ : State} {L : List (List Byte)} {z P : Nat}
    (hs : LvStart hE t₀ L z P) : LvI hE t₀ L z P 0 t₀ :=
  ⟨hs.base, fun _ _ => rfl, hs.r9, hs.v5, fun i hi => absurd hi (by omega_using []), fun i _ hi => hs.nodes i hi,
    Frame.refl _ _⟩

/-- A group of height `z + 1`. -/
theorem levelStep_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String)
    {z P : Nat} {L : List (List Byte)} {t₀ : State} (hs : LvStart hE t₀ L z P) {g : Nat} (hjP : 4 * g < P) {u : State}
    (hI : LvI hE t₀ L z P (4 * g) u) :
    WP isa (Tree.levelBody ⟨p.n, p.len⟩ name T.code) u fun u' => LvI hE t₀ L z P (4 * (g + 1)) u' ∧
      u'.z = decide (P ≤ 4 * g + 4) := by
  have hn := hz.n32
  have h16 := env_a16 hE.env
  have hc13 := hE.c_le hz
  have hbase : baseA σ S < 2 ^ 24 := hE.v1
  have hB : baseA σ S / 2 ^ (z + 1) ≤ baseA σ S := Nat.div_le_self _ _
  have hz14 := hs.z14
  have hPc := hs.Pc
  have hlen := hs.len
  have hu7 : u.gpr .r7 = BitVec.ofNat 32 z := by rw [hI.keep _ (by decide), hs.r7]
  have hu8 : u.gpr .r8 = BitVec.ofNat 32 P := by rw [hI.keep _ (by decide), hs.r8]
  refine WP.mono (group_ok hE hz T name (j := 4 * g) hI.base hu7 hz14 hI.v5 hI.r9 hu8
    (by omega_using [hB, hbase, hjP, hc13, hPc]) (by omega_using [hjP, hPc]) (by omega_using [hPc, hc13]))
    fun u' ⟨hb', gp⟩ => ?_
  -- the group's frame, as the nodes' places it leaves
  have hfit : ∀ i, i + 1 ≤ c + 8 → Layout.oN + i * p.n + p.n ≤ 28736 := fun i hi => node_fit hE hi
  have keepN : ∀ i, i < 2 * P → (i < 4 * g ∨ 4 * g + 4 ≤ i) →
      bytesAt u'.mem (at' S (Layout.oN + i * p.n)) p.n = bytesAt u.mem (at' S (Layout.oN + i * p.n)) p.n := by
    intro i hi hii
    have hf₁ := hfit i (by omega_using [hi, hPc])
    refine bytesAt_frame gp.frame (fun r hr => ?_) (by omega_using [hn])
    simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩)
    · exact dscr (Or.inr (by rw [laneA_eq, oN_eq]; omega_using [hk, hn])) (by omega_using [hf₁])
        (by rw [laneA_eq]; omega_using [hk, hn])
    · exact dscr (Or.inr (by rw [laneA_eq, oN_eq]; omega_using [hk, hn])) (by omega_using [hf₁])
        (by rw [laneA_eq]; omega_using [hk, hn])
    · exact (Offset.disjoint_base _ (by rw [oN_eq]; simp only [workUsed]; omega_using []) (by omega_using [hf₁]))
    · dsimp only [oR]; rw [oR_off]
      have hf₂ := hfit (4 * g + k) (by omega_using [hk, hjP, hPc])
      rcases hii with hii | hii
      · refine dscr (Or.inl ?_) (by omega_using [hf₁]) (by omega_using [hf₂])
        have := Nat.mul_le_mul_right p.n (show i + 1 ≤ 4 * g + k by omega_using [hii])
        rw [Nat.succ_mul] at this; omega_using [this]
      · refine dscr (Or.inr ?_) (by omega_using [hf₁]) (by omega_using [hf₂])
        have := Nat.mul_le_mul_right p.n (show 4 * g + k + 1 ≤ i by omega_using [hii, hk])
        rw [Nat.succ_mul] at this; omega_using [this]
  have hI' : LvI hE t₀ L z P (4 * (g + 1)) u' := by
    refine ⟨hb', fun r hr => by rw [gp.keep r hr, hI.keep r hr], by rw [gp.r9]; rfl, gp.v5,
      fun i hi hiP => ?_, fun i hi hiP => ?_, ?_⟩
    · by_cases hlo : i < 4 * g
      · rw [keepN i (by omega_using [hiP]) (Or.inl hlo), hI.new i hlo hiP]
      · have hk : i - 4 * g < 4 := by omega_using [hi, hlo]
        have e := gp.nodes (i - 4 * g) hk
        rw [show 4 * g + (i - 4 * g) = i by omega_using [hlo]] at e
        rw [e, getD_step _ _ _ _ _ _ _ _ (by rw [hlen]; omega_using [hiP]), nodeAdrs_fld h16,
          H_th hz _ (env_pk hE.env) (VG.Proof.SlhDsa.fld_length h16 _ _ _ _),
          show baseA σ S / 2 ^ (z + 1) + 4 * g + (i - 4 * g) = baseA σ S / 2 ^ (z + 1) + i by omega_using [hlo]]
        congr 2
        rw [show Layout.oN + 2 * (4 * g) * p.n + 2 * p.n * (i - 4 * g) = Layout.oN + 2 * i * p.n by
            rw [show 2 * i = 2 * (4 * g) + 2 * (i - 4 * g) by omega_using [hlo], Nat.add_mul,
              Nat.mul_comm 2 (i - 4 * g), Nat.mul_assoc (i - 4 * g), Nat.mul_comm (i - 4 * g)]; omega_using [],
          bytesAt_two, hI.old (2 * i) (by omega_using [hlo]) (by omega_using [hiP]),
          show Layout.oN + 2 * i * p.n + p.n = Layout.oN + (2 * i + 1) * p.n by
            rw [Nat.add_mul (2 * i) 1 p.n, Nat.one_mul]; omega_using [],
          hI.old (2 * i + 1) (by omega_using [hlo]) (by omega_using [hiP])]
    · rw [keepN i hiP (Or.inr (by omega_using [hi])), hI.old i (by omega_using [hi]) hiP]
    · refine hI.fr.trans (gp.frame.sub fun r hr => ?_)
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ hr), fun _ h => h⟩
        · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ hr), fun _ h => h⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        have hk := List.mem_range.mp hk
        refine ⟨⟨at' S Layout.oN, (c + 8) * p.n⟩, by simp [lvF], ?_⟩
        dsimp only [oR]; rw [oR_off]
        refine Offset.sub _ (by omega_using []) ?_
        have := Nat.mul_le_mul_right p.n (show 4 * g + k + 1 ≤ c + 8 by omega_using [hk, hjP, hPc])
        rw [Nat.succ_mul] at this; omega_using [this]
  exact ⟨hI', gp.zf⟩

/-- The groups of height `z + 1`, from the `2P` nodes `L` of height `z`. -/
theorem level_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String)
    {z P : Nat} {L : List (List Byte)} {t₀ : State} (hs : LvStart hE t₀ L z P) :
    WP isa (.loop (Tree.levelBody ⟨p.n, p.len⟩ name T.code) .ne) t₀ fun t' =>
      ∃ j, P ≤ j ∧ LvI hE t₀ L z P j t' := by
  let G := (P + 3) / 4
  refine WP.loop (M := isa) (Inv := fun m u => ∃ g, m = G - g ∧ g < G ∧ LvI hE t₀ L z P (4 * g) u)
    (fun m u hI => ?_) G t₀ ⟨0, by omega_using [], by have := hs.P1; omega_using [this], hs.lvi0⟩
  obtain ⟨g, rfl, hg, hI⟩ := hI
  have hjP : 4 * g < P := by omega_using [hg]
  refine WP.mono (levelStep_ok hE hz T name hs hjP hI) fun u' ⟨hI', hz'⟩ => ?_
  by_cases hc' : 4 * g + 4 < P
  · exact Or.inr ⟨by show some (!u'.z) = _; rw [hz', decide_eq_false (by omega_using [hc'])]; rfl,
      G - (g + 1), by omega_using [hg, hc'], g + 1, rfl, by omega_using [hc'], hI'⟩
  · exact Or.inl ⟨by show some (!u'.z) = _; rw [hz', decide_eq_true (by omega_using [hc'])]; rfl, 4 * (g + 1),
      by omega_using [hc'], hI'⟩

/-! ## A height -/

/-- The nodes at the entry state, and those of height `z₀ + r` above them. -/
abbrev L0 (p : Params) (σ : State) (S : BitVec 32) (c : Nat) : List (List Byte) := nodesAt p σ.mem (at' S Layout.oN) c
abbrev up (p : Params) (σ : State) (S : BitVec 32) (c z₀ : Nat) (pkSeed a16 : List Byte) (r : Nat) : List (List Byte) :=
  upNodes p pkSeed a16 (tyA σ S) (kpA σ S) (baseA σ S) z₀ (L0 p σ S c) r

/-- The authentication path's node `r` at the entry state. -/
abbrev oldA (p : Params) (σ : State) (AU : BitVec 32) (r : Nat) : List Byte :=
  bytesAt σ.mem (State.addr AU + BitVec.ofNat 64 (r * p.n)) p.n

/-- Before height `z₀ + r`. -/
structure HI (hE : Entry p σ S AU c h z₀ pkSeed a16) (r : Nat) (u : State) : Prop where
  base : Base hE u
  r6 : u.gpr .r6 = AU + BitVec.ofNat 32 (r * p.n)
  r7 : u.gpr .r7 = BitVec.ofNat 32 (z₀ + r)
  r8 : u.gpr .r8 = BitVec.ofNat 32 (2 ^ (h - r))
  r10 : u.gpr .r10 = BitVec.ofNat 32 (idxA σ S / 2 ^ (z₀ + r))
  r11 : u.gpr .r11 = BitVec.ofNat 32 (capB σ S / 2 ^ (z₀ + r))
  v5 : V5 S u.mem (baseA σ S / 2 ^ (z₀ + r + 1))
  nodes : ∀ i < 2 ^ (h - r), bytesAt u.mem (at' S (Layout.oN + i * p.n)) p.n = (up p σ S c z₀ pkSeed a16 r).getD i []
  auth : ∀ r' < h, bytesAt u.mem (State.addr AU + BitVec.ofNat 64 (r' * p.n)) p.n =
    if r' < r then xorB (oldA p σ AU r') (pick p.n (up p σ S c z₀ pkSeed a16 r') (capB σ S / 2 ^ (z₀ + r')) (idxA σ S)
      (z₀ + r'))
    else oldA p σ AU r'

theorem length_L0 : (L0 p σ S c).length = c := by simp [L0, nodesAt]

theorem length_up (hE : Entry p σ S AU c h z₀ pkSeed a16) {r : Nat} (hr : r ≤ h) :
    (up p σ S c z₀ pkSeed a16 r).length = 2 ^ (h - r) := by
  rw [up, length_upNodes, length_L0, hE.cnt, Nat.pow_div hr (by decide)]

theorem pow_half {h r : Nat} (hr : r < h) : 2 ^ (h - r) / 2 = 2 ^ (h - (r + 1)) := by
  rw [show h - r = h - (r + 1) + 1 by omega_using [hr], Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]

theorem pow_le {h r : Nat} : 2 ^ (h - r) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega_using [])

theorem addr_toNat (a : BitVec 32) : (State.addr a).toNat = a.toNat := by
  simp only [State.addr, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := a.isLt; omega_using [this])

theorem au_fit (hE : Entry p σ S AU c h z₀ pkSeed a16) : AU.toNat + h * p.n ≤ 2 ^ 32 := by
  have := hE.reg.out_fit; simp only at this; rw [addr_toNat] at this; exact this

theorem path_le {r : Nat} (hr : r < h) : r * p.n + p.n ≤ h * p.n := by
  have := Nat.mul_le_mul_right p.n (show r + 1 ≤ h by omega_using [hr]); rwa [Nat.succ_mul] at this

theorem addrAU (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {r : Nat} (hr : r < h) :
    State.addr (AU + BitVec.ofNat 32 (r * p.n)) = State.addr AU + BitVec.ofNat 64 (r * p.n) :=
  addr_add (by have := au_fit hE; have := path_le (p := p) hr; have := hz.n16; omega_using [‹AU.toNat + h * p.n ≤ _›,
    ‹r * p.n + p.n ≤ h * p.n›, ‹16 ≤ p.n›])

theorem path_disj (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {r : Nat} (hr : r < h) :
    ∀ R ∈ lvF p S c, Region.Disjoint ⟨State.addr AU + BitVec.ofNat 64 (r * p.n), p.n⟩ R := by
  have hn := hz.n32
  have hfit := hE.nodes_fit
  have hl := path_le (p := p) hr
  intro R hR
  simp only [lvF, t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hR
  rcases hR with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | rfl) | rfl
  · exact hE.dAU hl (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])
  · exact hE.dAU hl (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])
  · exact (hE.reg.out_scr.sub_left (Offset.sub_base _ hl)).sub_right (Region.sub_prefix (by rw [oSigTmp_eq]; decide))
  · exact hE.dAU hl (by rw [oSigTmp_eq]; omega_using [hfit])

/-- Two nodes of the path. -/
theorem path_two (hE : Entry p σ S AU c h z₀ pkSeed a16) {r r' : Nat} (hr : r < h) (hr' : r' < h) (hne : r ≠ r') :
    Region.Disjoint ⟨State.addr AU + BitVec.ofNat 64 (r * p.n), p.n⟩ ⟨State.addr AU + BitVec.ofNat 64 (r' * p.n), p.n⟩ := by
  have hfit := au_fit hE
  have hc : r * p.n + p.n ≤ r' * p.n ∨ r' * p.n + p.n ≤ r * p.n := by
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · left; have := Nat.mul_le_mul_right p.n (show r + 1 ≤ r' by omega_using [h']); rwa [Nat.succ_mul] at this
    · right; have := Nat.mul_le_mul_right p.n (show r' + 1 ≤ r by omega_using [h']); rwa [Nat.succ_mul] at this
  exact Offset.disjoint _ hc (by have := path_le (p := p) hr; omega_using [this, hfit])
    (by have := path_le (p := p) hr'; omega_using [this, hfit])

/-- After the scan of height `z₀ + r`, from `u`. -/
def ScanQ0 (hE : Entry p σ S AU c h z₀ pkSeed a16) (r : Nat) (u t₁ : State) : Prop :=
  Base hE t₁ ∧ (∀ g ∉ SR, g ≠ .r3 → t₁.gpr g = u.gpr g) ∧
    bytesAt t₁.mem (State.addr AU + BitVec.ofNat 64 (r * p.n)) p.n =
      xorB (bytesAt u.mem (State.addr AU + BitVec.ofNat 64 (r * p.n)) p.n)
        (pick p.n (up p σ S c z₀ pkSeed a16 r) (capB σ S / 2 ^ (z₀ + r)) (idxA σ S) (z₀ + r)) ∧
    Frame [⟨State.addr AU + BitVec.ofNat 64 (r * p.n), p.n⟩] u.mem t₁.mem

/-- The scan of height `z₀ + r`. -/
theorem scan_part (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {r : Nat} (hr : r < h) {u : State}
    (hI : HI hE r u) :
    WP isa (.seq (.block Tree.scanInit) (.loop (.block (Tree.scanBody ⟨p.n, p.len⟩)) .ne)) u (ScanQ0 hE r u) := by
  have hn := hz.n32
  have hh := hE.h_le
  have hc13 := hE.c_le hz
  have hcnt := hE.cnt
  have hfitS := hE.scr_fit
  have hcap := hE.nodes_fit
  have hidx : idxA σ S < 2 ^ 31 := hE.v4
  have hcap0 : capB σ S < 2 ^ 24 := hE.v0
  have hpow : 2 ^ (h - r) ≤ 2 ^ h := pow_le
  have hl := path_le (p := p) hr
  have hfitn : ∀ i < 2 ^ (h - r), Layout.oN + i * p.n + p.n ≤ 28736 := fun i hi => node_fit hE (by omega_using [hi, hpow, hcnt])
  have hNa : State.addr (S + BitVec.ofNat 32 Layout.oN) = at' S Layout.oN := hE.addrS (by decide)
  have hnd : ∀ i < 2 ^ (h - r), State.addr (S + BitVec.ofNat 32 Layout.oN) + BitVec.ofNat 64 (i * p.n) =
      at' S (Layout.oN + i * p.n) := fun _ _ => by rw [hNa, ofNat_add']
  have hcn : 2 ^ (h - r) * p.n ≤ c * p.n := Nat.mul_le_mul_right _ (by omega_using [hpow, hcnt])
  exact scan_ok hz (NB := S + BitVec.ofNat 32 Layout.oN) (AP := AU + BitVec.ofNat 32 (r * p.n))
    (c := 2 ^ (h - r)) (I := idxA σ S / 2 ^ (z₀ + r)) (A := capB σ S / 2 ^ (z₀ + r)) hI.base.r5 hI.r6 hI.r8 hI.r10
    hI.r11 Nat.one_le_two_pow (by omega_using [hpow, hcnt, hc13])
    (by have := Nat.div_le_self (idxA σ S) (2 ^ (z₀ + r)); omega_using [this, hidx])
    (by have := Nat.div_le_self (capB σ S) (2 ^ (z₀ + r)); omega_using [this, hcap0])
    (by rw [hE.toNatS (by decide)]; rw [oN_eq] at hcap ⊢; have : c * p.n ≤ (c + 8) * p.n := Nat.mul_le_mul_right _
          (by omega_using []); omega_using [hfitS, hcap, hcn, this])
    (by rw [show (AU + BitVec.ofNat 32 (r * p.n)).toNat = AU.toNat + r * p.n by
          rw [← addr_toNat, addrAU hE hz hr, BitVec.toNat_add, addr_toNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (a := r * p.n) (by have := au_fit hE; omega_using [this, hl]),
            Nat.mod_eq_of_lt (by have := au_fit hE; omega_using [this, hl])]]
        have := au_fit hE; omega_using [this, hl])
    (fun i hi => by rw [hnd i hi]; exact hE.inScr' hI.base.wr (by omega_using [hfitn i hi]))
    (by rw [addrAU hE hz hr]; exact hE.inAU hI.base.wr hl (by have := hz.n16; omega_using [this]))
    (fun i hi => by rw [hnd i hi, addrAU hE hz hr]; exact hE.dAU hl (by rw [oSigTmp_eq]; omega_using [hfitn i hi]))
    fun t₁ hg₁ sp₁ rd₁ wr₁ by₁ f₁ => by
      rw [addrAU hE hz hr] at by₁ f₁
      refine ⟨hI.base.ofFrame rd₁ wr₁ sp₁
        (fun g hg => hg₁ g (by rcases lr_mem hg with rfl | rfl <;> decide) (by rcases lr_mem hg with rfl | rfl <;> decide))
        f₁ (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          exact ⟨⟨State.addr AU, h * p.n⟩, by simp [lch], Offset.sub_base _ hl⟩)
        (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          exact (hE.dAU hl (by rw [oSigTmp_eq]; decide)).symm),
      hg₁, ?_, f₁⟩
      rw [hNa] at by₁
      exact scan_pick (length_up hE (by omega_using [hr])) (fun i hi => by rw [ofNat_add']; exact hI.nodes i hi) by₁

theorem halve_eq : Tree.halve = [.mov .r8 (.shifted .r8 .lsr 1), .mov .r9 (.imm 0)] := rfl

/-- The halving after the scan: what the groups start from. -/
theorem halve_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {r : Nat} (hr : r < h) {u t₁ : State}
    (hI : HI hE r u) (hq : ScanQ0 hE r u t₁) :
    WP isa (.block Tree.halve) t₁ fun t₃ =>
      LvStart hE t₃ (up p σ S c z₀ pkSeed a16 r) (z₀ + r) (2 ^ (h - (r + 1))) ∧
      (∀ g ∈ [Reg.r6, .r7, .r10, .r11], t₃.gpr g = u.gpr g) ∧ t₃.mem = t₁.mem := by
  have hn := hz.n32
  have hh := hE.h_le
  have hcnt := hE.cnt
  have hpow : 2 ^ (h - r) ≤ 2 ^ h := pow_le
  have hl := path_le (p := p) hr
  have hfitn : ∀ i < 2 ^ (h - r), Layout.oN + i * p.n + p.n ≤ 28736 := fun i hi => node_fit hE (by omega_using [hi, hpow, hcnt])
  obtain ⟨hb₁, hg₁, hp₁, hf₁⟩ := hq
  have hPc : 2 * 2 ^ (h - (r + 1)) = 2 ^ (h - r) := by
    rw [show h - r = h - (r + 1) + 1 by omega_using [hr], Nat.pow_succ, Nat.mul_comm]
  rw [halve_eq]
  refine wp_mov (eval_lsr (by decide)) fun t₂ u₂ => wp_mov (eval_imm (by decide)) fun t₃ u₃ => WP.block_nil ?_
  have hb₃ : Base hE t₃ := (hb₁.upd u₂ ⟨by decide, by decide⟩).upd u₃ ⟨by decide, by decide⟩
  have k₃ : ∀ g ∈ [Reg.r6, .r7, .r10, .r11], t₃.gpr g = u.gpr g := fun g hg => by
    have hg' : g ∉ SR ∧ g ≠ .r3 ∧ g ≠ .r8 ∧ g ≠ .r9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> decide
    rw [u₃.other _ hg'.2.2.2, u₂.other _ hg'.2.2.1, hg₁ g hg'.1 hg'.2.1]
  have hm₃ : t₃.mem = t₁.mem := by rw [u₃.mem, u₂.mem]
  have h8 : t₃.gpr .r8 = BitVec.ofNat 32 (2 ^ (h - (r + 1))) := by
    rw [u₃.other _ (by decide), u₂.gpr, hg₁ _ (by decide) (by decide), hI.r8,
      shr1 (by have : 2 ^ h ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega_using [hh]); omega_using [this, hpow]),
      pow_half hr]
  have hnodes₁ : ∀ i < 2 ^ (h - r), bytesAt t₁.mem (at' S (Layout.oN + i * p.n)) p.n =
      (up p σ S c z₀ pkSeed a16 r).getD i [] := fun i hi => by
    rw [bytesAt_frame hf₁ (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact (hE.dAU hl (by rw [oSigTmp_eq]; omega_using [hfitn i hi])).symm) (by omega_using [hn]),
      hI.nodes i hi]
  refine ⟨⟨hb₃, by rw [k₃ _ (by decide), hI.r7], by omega_using [hr, hh],
    by rw [V5, hm₃, readW_frame hf₁ (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact (hE.dAU hl (by rw [oSigTmp_eq]; decide)).symm)]; exact hI.v5,
    by rw [u₃.gpr]; rfl, h8, Nat.one_le_two_pow,
    by rw [hPc]; omega_using [hpow, hcnt], by rw [hPc]; exact length_up hE (by omega_using [hr]),
    fun i hi => by rw [hm₃]; exact hnodes₁ i (by omega_using [hi, hPc])⟩, k₃, hm₃⟩

theorem nextHeight_eq (L : Layout) : Tree.nextHeight L =
    [.dp .add .r6 .r6 (.imm (BitVec.ofNat 32 L.n)), .dp .add .r7 .r7 (.imm 1), .mov .r10 (.shifted .r10 .lsr 1),
      .mov .r11 (.shifted .r11 .lsr 1), .ldr .r1 .r4 1276, .mov .r1 (.shifted .r1 .lsr 1), .str .r1 .r4 1276,
      .cmp .r8 (.imm 1)] := rfl

/-- After the groups: the next node of the path, `z + 1` and the shifted values with it. -/
theorem next_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {r : Nat} (hr : r < h) {u t₁ t₃ t₄ : State}
    {j : Nat} (hI : HI hE r u)
    (hp₁ : bytesAt t₁.mem (State.addr AU + BitVec.ofNat 64 (r * p.n)) p.n =
      xorB (bytesAt u.mem (State.addr AU + BitVec.ofNat 64 (r * p.n)) p.n)
        (pick p.n (up p σ S c z₀ pkSeed a16 r) (capB σ S / 2 ^ (z₀ + r)) (idxA σ S) (z₀ + r)))
    (hf₁ : Frame [⟨State.addr AU + BitVec.ofNat 64 (r * p.n), p.n⟩] u.mem t₁.mem)
    (hk₃ : ∀ g ∈ [Reg.r6, .r7, .r10, .r11], t₃.gpr g = u.gpr g) (hm₃ : t₃.mem = t₁.mem)
    (h83 : t₃.gpr .r8 = BitVec.ofNat 32 (2 ^ (h - (r + 1)))) (hj : 2 ^ (h - (r + 1)) ≤ j)
    (hLv : LvI hE t₃ (up p σ S c z₀ pkSeed a16 r) (z₀ + r) (2 ^ (h - (r + 1))) j t₄) :
    WP isa (.block (Tree.nextHeight ⟨p.n, p.len⟩)) t₄ fun u' =>
      HI hE (r + 1) u' ∧ u'.z = decide (2 ^ (h - (r + 1)) = 1) := by
  have hn := hz.n32
  have hh := hE.h_le
  have hfit := hE.scr_fit
  have hidx : idxA σ S < 2 ^ 32 := by have := hE.v4; omega_using [this]
  have hcap : capB σ S < 2 ^ 32 := by have := hE.v0; omega_using [this]
  have hbase : baseA σ S < 2 ^ 32 := by have := hE.v1; omega_using [this]
  have hP : 2 ^ (h - (r + 1)) < 2 ^ 32 := by
    have : 2 ^ (h - (r + 1)) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega_using [hh])
    omega_using [this]
  rw [nextHeight_eq]
  refine wp_dp (eval_imm (encodable_n hz)) fun v₁ w₁ => wp_dp (eval_imm (by decide)) fun v₂ w₂ =>
    wp_mov (eval_lsr (by decide)) fun v₃ w₃ => wp_mov (eval_lsr (by decide)) fun v₄ w₄ => ?_
  have hb₄ : Base hE v₄ := (((hLv.base.upd w₁ ⟨by decide, by decide⟩).upd w₂ ⟨by decide, by decide⟩).upd w₃
    ⟨by decide, by decide⟩).upd w₄ ⟨by decide, by decide⟩
  refine wp_ldrS hb₄.r4 (by decide) hfit (by rw [hb₄.rd, hb₄.wr]; exact hE.inScr' rfl (by decide)) fun v₅ w₅ =>
    wp_mov (eval_lsr (by decide)) fun v₆ w₆ => ?_
  have hb₆ : Base hE v₆ := (hb₄.upd w₅ ⟨by decide, by decide⟩).upd w₆ ⟨by decide, by decide⟩
  refine wp_strS hb₆.r4 (by decide) hfit (by rw [hb₆.wr]; exact hE.inScr rfl (by decide)) fun v₇ w₇ =>
    wp_cmp (eval_imm (by decide)) fun v₈ g₈ f₈ => WP.block_nil ?_
  have hw₇ : v₇.mem = t₄.mem.writeW (at' S (Layout.oVar 3 5)) (v₆.gpr .r1) := by
    rw [w₇.mem, w₆.mem, w₅.mem, w₄.mem, w₃.mem, w₂.mem, w₁.mem]; rfl
  have hb₈ : Base hE v₈ := (hb₆.v5 (t' := v₇) w₇.mem w₇.rd w₇.wr w₇.sp
    fun r _ => by rw [w₇.gpr]).regs f₈.mem f₈.rd f₈.wr f₈.sp fun r _ => by rw [g₈]
  have g₈' : ∀ g, g ≠ .r6 → g ≠ .r7 → g ≠ .r10 → g ≠ .r11 → g ≠ .r1 → v₈.gpr g = t₄.gpr g := fun g a b c d e => by
    rw [g₈, w₇.gpr, w₆.other _ e, w₅.other _ e, w₄.other _ d, w₃.other _ c, w₂.other _ b, w₁.other _ a]
  have hv1 : v₆.gpr .r1 = BitVec.ofNat 32 (baseA σ S / 2 ^ (z₀ + (r + 1) + 1)) := by
    rw [w₆.gpr, w₅.gpr, w₄.mem, w₃.mem, w₂.mem, w₁.mem]
    have := hLv.v5
    rw [V5] at this
    rw [show (1276 : Nat) = Layout.oVar 3 5 from rfl, this, shr_div hbase, show z₀ + r + 1 + 1 = z₀ + (r + 1) + 1 by
      omega_using []]
  have hwf : Frame [⟨at' S (Layout.oVar 3 5), 4⟩] t₄.mem v₈.mem := by rw [f₈.mem, hw₇]; exact frame_writeW32 _ _ _
  have hl := path_le (p := p) hr
  refine ⟨⟨hb₈, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun r' hr' => ?_⟩, ?_⟩
  · rw [g₈, w₇.gpr, w₆.other _ (by decide), w₅.other _ (by decide), w₄.other _ (by decide), w₃.other _ (by decide),
      w₂.other _ (by decide), w₁.gpr]; simp only [dpAp]
    rw [hLv.keep _ (by decide), hk₃ _ (by decide), hI.r6, BitVec.add_assoc, ofNat_add32, Nat.succ_mul]
  · rw [g₈, w₇.gpr, w₆.other _ (by decide), w₅.other _ (by decide), w₄.other _ (by decide), w₃.other _ (by decide),
      w₂.gpr]; simp only [dpAp]
    rw [w₁.other _ (by decide), hLv.keep _ (by decide), hk₃ _ (by decide), hI.r7, add_one32, Nat.add_assoc]
  · rw [g₈' _ (by decide) (by decide) (by decide) (by decide) (by decide), hLv.keep _ (by decide), h83]
  · rw [g₈, w₇.gpr, w₆.other _ (by decide), w₅.other _ (by decide), w₄.other _ (by decide), w₃.gpr,
      w₂.other _ (by decide), w₁.other _ (by decide), hLv.keep _ (by decide), hk₃ _ (by decide), hI.r10, shr_div hidx,
      Nat.add_assoc]
  · rw [g₈, w₇.gpr, w₆.other _ (by decide), w₅.other _ (by decide), w₄.gpr, w₃.other _ (by decide),
      w₂.other _ (by decide), w₁.other _ (by decide), hLv.keep _ (by decide), hk₃ _ (by decide), hI.r11, shr_div hcap,
      Nat.add_assoc]
  · rw [V5, f₈.mem, hw₇, Mem.readW_writeW_self32, hv1]
  · have hf₁ := node_fit hE (i := i) (by
      have hp : 2 ^ (h - (r + 1)) ≤ 2 ^ h := pow_le
      have hc := hE.cnt; omega_using [hi, hp, hc])
    rw [bytesAt_frame hwf (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        rw [oVar3_eq]; exact dscr (Or.inr (by rw [oN_eq]; omega_using [])) (by omega_using [hf₁]) (by decide))
      (by omega_using [hn]),
      hLv.new i (by omega_using [hi, hj]) hi, up, up, upNodes_succ]
  · rw [bytesAt_frame hwf (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact hE.dAU (path_le (p := p) hr') (by rw [oVar3_eq, oSigTmp_eq]; decide)) (by omega_using [hn]),
      bytesAt_frame hLv.fr (path_disj hE hz hr') (by omega_using [hn]), hm₃]
    by_cases e : r' = r
    · subst e
      rw [hp₁, hI.auth r' hr', ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
    · rw [bytesAt_frame hf₁ (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact path_two hE hr' hr e) (by omega_using [hn]),
        hI.auth r' hr']
      by_cases hlt : r' < r
      · rw [ite_eq_left hlt, ite_eq_left (by omega_using [hlt])]
      · rw [ite_eq_right hlt, ite_eq_right (by omega_using [hlt, e])]
  · rw [f₈.z, w₇.gpr, w₆.other _ (by decide), w₅.other _ (by decide), w₄.other _ (by decide), w₃.other _ (by decide),
      w₂.other _ (by decide), w₁.other _ (by decide), hLv.keep _ (by decide), h83]
    exact z_sub1 hP

theorem wp_seq_seq {a b c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa (.seq a b) s fun t => WP isa c t Q) : WP isa (.seq a (.seq b c)) s Q :=
  WP.seq (WP.mono (WP.seq_iff.mp h) fun _ h' => WP.seq h')

/-- Height `z₀ + r`: the scan, then the nodes of the height above. -/
theorem height_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String)
    {r : Nat} (hr : r < h) {u : State} (hI : HI hE r u) :
    WP isa (Tree.heightBody ⟨p.n, p.len⟩ name T.code) u fun u' => HI hE (r + 1) u' ∧
      u'.z = decide (2 ^ (h - (r + 1)) = 1) := by
  unfold Tree.heightBody
  refine wp_seq_seq (WP.mono (scan_part hE hz hr hI) fun t₁ hq => ?_)
  refine WP.seq (WP.mono (halve_ok hE hz hr hI hq) fun t₃ ⟨hs, hk₃, hm₃⟩ => ?_)
  refine WP.seq (WP.mono (level_ok hE hz T name hs) fun t₄ ⟨j, hj, hLv⟩ => ?_)
  exact next_ok hE hz hr hI hq.2.2.1 hq.2.2.2 hk₃ hm₃ hs.r8 hj hLv

end VG.Proof.SlhDsa.Arm.Levels
