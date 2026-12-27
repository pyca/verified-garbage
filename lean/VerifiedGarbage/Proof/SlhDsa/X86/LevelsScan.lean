module

public import VerifiedGarbage.Proof.SlhDsa.X86.LevelsCtx
public import VerifiedGarbage.Proof.SlhDsa.X86.LevelsTaint
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.X86.Copy

/-!
# SLH-DSA on x86 (32-bit), `levels`: a height's scan

The invariants of `levels` at the start of height `Z0 + k` (`HI`), during
its scan (`SI`) and during its level (`LI`): the variables of frame 4
(`VarsAt`), the nodes of the height (`NodesAt`), the path's nodes done and
those left (`AuthAt`), and, in the scan, the selected node (`selB`). The
pieces of the scan: `scanInit` (`scanInit_piece`), a pass of `scanBody`
(`scanStep_piece`), and `halve` (`halve_piece`), which XORs the selected
node into the path's.
-/

-- separate module: the scan's proofs, rebuilt without the lanes' proofs.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Levels

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Tree
open VG.Proof.MlKem.X86 (Piece P0 E0)

/-! ## The invariants -/

section
variable (s₀ : State)

/-- Variable `i` of frame 4 in memory `m`. -/
abbrev vr (m : Mem) (i : Nat) : BitVec 32 := m.readW (at' (SA s₀) (Layout.oVar 4 i)) 32
/-- The number of nodes of height `Z0 + k`. -/
abbrev cnt (k : Nat) : Nat := 2 ^ (heightsOf s₀ - k)
/-- The index of the first node, and of the sibling, at height `Z0 + k`. -/
abbrev capK (k : Nat) : Nat := V s₀ 5 / 2 ^ k
abbrev sibK (k : Nat) : Nat := V s₀ 0 / 2 ^ k ^^^ 1
/-- The nodes' area of `scratch`. -/
abbrev NR : Region := ⟨at' (SA s₀) 12640, 17664⟩
end

variable (p : Params) (stack : Nat)

/-- The variables of height `Z0 + k`. -/
def VarsAt (s₀ : State) (m : Mem) (k : Nat) : Prop :=
  vr s₀ m 0 = BitVec.ofNat 32 (V s₀ 0 / 2 ^ k) ∧ vr s₀ m 5 = BitVec.ofNat 32 (V s₀ 5 / 2 ^ k) ∧
    vr s₀ m 6 = BitVec.ofNat 32 (V s₀ 6 / 2 ^ k) ∧ vr s₀ m 7 = VW s₀ 7 ∧ vr s₀ m 8 = VW s₀ 8 ∧
    vr s₀ m 1 = BitVec.ofNat 32 (Z0 s₀ + k)

/-- Nodes `lo` to `hi` of height `Z0 + k` at their places. -/
def NodesAt (s₀ : State) (m : Mem) (k lo hi : Nat) : Prop :=
  ∀ base, V s₀ 6 = base / 2 ^ (Z0 s₀ + 1) → ∀ i, lo ≤ i → i < hi →
    bytesAt m (ND s₀ + BitVec.ofNat 64 (i * p.n)) p.n = (up p s₀ base k).getD i []

/-- The path's nodes of the heights below `Z0 + k` done, and the others as
they were. -/
def AuthAt (s₀ : State) (m : Mem) (k : Nat) : Prop :=
  (∀ cap idx base, V s₀ 6 = base / 2 ^ (Z0 s₀ + 1) → V s₀ 5 = cap / 2 ^ Z0 s₀ → V s₀ 0 = idx / 2 ^ Z0 s₀ →
    ∀ r < k, bytesAt m (AU s₀ + BitVec.ofNat 64 (r * p.n)) p.n =
      xorB (orig p s₀ r) (pick p.n (up p s₀ base r) (cap / 2 ^ (Z0 s₀ + r)) idx (Z0 s₀ + r))) ∧
  ∀ r, k ≤ r → r < heightsOf s₀ → bytesAt m (AU s₀ + BitVec.ofNat 64 (r * p.n)) p.n = orig p s₀ r

/-- At the start of height `Z0 + k`. -/
structure HI (k : Nat) (s₀ s : State) : Prop where
  core : Core p stack s₀ s
  esi : s.gpr .esi = BitVec.ofNat 32 (cnt s₀ k)
  vars : VarsAt s₀ s.mem k
  nodes : NodesAt p s₀ s.mem k 0 (cnt s₀ k)
  auth : AuthAt p s₀ s.mem k

/-- Byte `j` of the node the scan selects after `i` nodes. -/
def selB (s₀ : State) (m : Mem) (k i j : Nat) : Byte :=
  if capK s₀ k ≤ sibK s₀ k ∧ sibK s₀ k < capK s₀ k + i then
    m (ND s₀ + BitVec.ofNat 64 ((sibK s₀ k - capK s₀ k) * p.n + j)) else 0

/-- After `i` passes of the scan of height `Z0 + k`. -/
structure SI (k i : Nat) (s₀ s : State) : Prop extends HI p stack k s₀ s where
  edi : s.gpr .edi = BitVec.ofNat 32 i
  v3 : vr s₀ s.mem 3 = BitVec.ofNat 32 (sibK s₀ k)
  sel : ∀ j < p.n, s.mem (at' (SA s₀) (oSel + j)) = selB p s₀ s.mem k i j

/-- After `g` groups of the level above height `Z0 + k`: the nodes of height
`Z0 + k + 1` below `4g` computed, and those of height `Z0 + k` from `8g`
as they were. -/
structure LI (k g : Nat) (s₀ s : State) : Prop where
  core : Core p stack s₀ s
  esi : s.gpr .esi = BitVec.ofNat 32 (cnt s₀ k / 2)
  edi : s.gpr .edi = BitVec.ofNat 32 (4 * g)
  vars : VarsAt s₀ s.mem k
  auth : AuthAt p s₀ s.mem (k + 1)
  fresh : NodesAt p s₀ s.mem (k + 1) 0 (min (4 * g) (cnt s₀ k / 2))
  old : NodesAt p s₀ s.mem k (8 * g) (cnt s₀ k)

/-- The precondition, for `h` heights. -/
abbrev PreH (H : Nat) (s₀ : State) : Prop := Pre p stack s₀ ∧ heightsOf s₀ = H

/-- The public data. -/
abbrev Pub : State → State → Prop := (levelsContract p stack).pub

/-! ## What two runs agree on -/

section
variable {p : Params} {stack : Nat} {s₀ s₀' : State} (hp : Pub p stack s₀ s₀')
include hp

theorem pub_ebx : s₀.gpr .ebx = s₀'.gpr .ebx := hp.1
theorem pub_E1 : E1 s₀ = E1 s₀' := by simp only [E1, E0, hp.2.1]
theorem pub_noOf : noOf s₀ = noOf s₀' := by simp only [noOf, hp.1, hp.2.2.1]
theorem pub_h : heightsOf s₀ = heightsOf s₀' := by simp only [heightsOf, hp.2.2.2.1]
theorem pub_z0 : Z0 s₀ = Z0 s₀' := by simp only [Z0, hp.2.2.2.2.1]
theorem pub_arg3 : arg s₀ 3 = arg s₀' 3 := hp.2.2.2.2.2

end

/-! ## Facts about the layout -/

theorem oVar4 (i : Nat) : Layout.oVar 4 i = 2912 + 8 * i := rfl
theorem oSel_eq : oSel = 2992 := rfl

/-- A region of frame 4. -/
theorem f4_sub (S : Addr) {o l : Nat} (h₁ : 2912 ≤ o) (h₂ : o + l ≤ 3040) :
    Region.Sub ⟨at' S o, l⟩ ⟨at' S (Layout.oFrame 4), 128⟩ :=
  Offset.sub S (by simp only [Layout.oFrame, Layout.oVars]; omega_using [h₁])
    (by simp only [Layout.oFrame, Layout.oVars]; omega_using [h₂])

section
variable {p : Params} {stack : Nat} {s₀ : State}

theorem wr_f4 : (⟨at' (SA s₀) (Layout.oFrame 4), 128⟩ : Region) ∈ Wr p stack s₀ := by simp [Wr, levelsChanges]
theorem wr_auth : (⟨AU s₀, heightsOf s₀ * p.n⟩ : Region) ∈ Wr p stack s₀ := by simp [Wr]
theorem wr_nodes : (⟨ND s₀, (Cn s₀ + 8) * p.n⟩ : Region) ∈ Wr p stack s₀ := by simp [Wr, levelsChanges]

/-- Writes within frame 4 are within `Wr`. -/
theorem sub_f4 {o l : Nat} (h₁ : 2912 ≤ o) (h₂ : o + l ≤ 3040) :
    ∃ r' ∈ Wr p stack s₀, Region.Sub ⟨at' (SA s₀) o, l⟩ r' := ⟨_, wr_f4, f4_sub _ h₁ h₂⟩

end

/-! ## Through frames -/

section
variable {p : Params} {stack : Nat} {s₀ : State}

theorem VarsAt.frame {m m' : Mem} {k : Nat} (h : VarsAt s₀ m k) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ i ∈ [0, 5, 6, 7, 8, 1], ∀ r ∈ rs, Region.Disjoint ⟨at' (SA s₀) (Layout.oVar 4 i), 4⟩ r) :
    VarsAt s₀ m' k := by
  have e : ∀ i ∈ [0, 5, 6, 7, 8, 1], vr s₀ m' i = vr s₀ m i := fun i hi =>
    hf.readW (Region.contains_self _ _) (hd i hi) (by decide)
  obtain ⟨h0, h5, h6, h7, h8, h1⟩ := h
  exact ⟨by rw [e 0 (by simp), h0], by rw [e 5 (by simp), h5], by rw [e 6 (by simp), h6], by rw [e 7 (by simp), h7],
    by rw [e 8 (by simp), h8], by rw [e 1 (by simp), h1]⟩

theorem NodesAt.frame (hp : Pre p stack s₀) {m m' : Mem} {k lo hi : Nat} (h : NodesAt p s₀ m k lo hi)
    (hhi : hi ≤ Cn s₀ + 8) {rs : List Region} (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint (NR s₀) r) :
    NodesAt p s₀ m' k lo hi := by
  obtain ⟨hno, h₁, h₂⟩ := hp.no
  intro base hb i hlo hi
  rw [← h base hb i hlo hi]
  refine bytesAt_congr fun j hj => ?_
  have hle : (i + 1) * p.n ≤ (Cn s₀ + 8) * p.n := Nat.mul_le_mul_right _ (by omega_using [hi, hhi])
  rw [Nat.add_mul, Nat.one_mul] at hle
  refine hf.bytes (R := ⟨ND s₀ + BitVec.ofNat 64 (i * p.n), p.n⟩) (fun r hr => (hd r hr).sub_left ?_)
    (show p.n ≤ 2 ^ 64 by omega_using [hle, h₂]) hj
  rw [hno, add_add]
  exact Offset.sub _ (by omega_using [h₁]) (by omega_using [hle, h₂])

theorem AuthAt.frame (hp : Pre p stack s₀) {m m' : Mem} {k : Nat} (hk : k ≤ heightsOf s₀) (h : AuthAt p s₀ m k)
    {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨AU s₀, heightsOf s₀ * p.n⟩ r) : AuthAt p s₀ m' k := by
  have hl : (AU s₀).toNat + heightsOf s₀ * p.n ≤ 2 ^ 32 := hp.regs.out_fit
  have hb : ∀ r < heightsOf s₀, bytesAt m' (AU s₀ + BitVec.ofNat 64 (r * p.n)) p.n =
      bytesAt m (AU s₀ + BitVec.ofNat 64 (r * p.n)) p.n := fun r hr => by
    have hle : (r + 1) * p.n ≤ heightsOf s₀ * p.n := Nat.mul_le_mul_right _ hr
    rw [Nat.add_mul, Nat.one_mul] at hle
    refine bytesAt_congr fun j hj => ?_
    refine hf.bytes (R := ⟨AU s₀ + BitVec.ofNat 64 (r * p.n), p.n⟩) (fun x hx => (hd x hx).sub_left ?_)
      (show p.n ≤ 2 ^ 64 by omega_using [hle, hl]) hj
    exact Offset.sub_base _ hle
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨fun cap idx base e₁ e₂ e₃ r hr => by
      rw [hb r (by omega_using [hr, hk])]; exact h₁ cap idx base e₁ e₂ e₃ r hr,
    fun r h₃ h₄ => by rw [hb r h₄]; exact h₂ r h₃ h₄⟩

end

/-! ## Small facts -/

theorem frame2 {a b : Region} {m₁ m₂ m₃ : Mem} (f₁ : Frame [a] m₁ m₂) (f₂ : Frame [b] m₂ m₃) : Frame [a, b] m₁ m₃ :=
  (f₁.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr]).trans
    (f₂.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr])

/-- A word of `scratch` outside a write. -/
theorem readW_off {m m' : Mem} {S : Addr} {rs : List Region} (hf : Frame rs m m') {o : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' S o, 4⟩ r) : m'.readW (at' S o) 32 = m.readW (at' S o) 32 :=
  hf.readW (Region.contains_self _ _) hd (by decide)

theorem ofNat_xor1 {x : Nat} (hx : x < 2 ^ 32) : BitVec.ofNat 32 x ^^^ 1 = BitVec.ofNat 32 (x ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx (by decide))]
  rfl

theorem at'_add (S : Addr) (a b : Nat) : at' S a + BitVec.ofNat 64 b = at' S (a + b) := add_add S a b

theorem xor0 (x : Byte) : x ^^^ 0 = x := BitVec.xor_zero
theorem zxor (x : Byte) : 0 ^^^ x = x := BitVec.zero_xor

theorem n4 {n : Nat} (hn : n = 16 ∨ n = 32) : 4 * (n / 4) = n := by rcases hn with rfl | rfl <;> rfl

/-- A byte of `scratch` outside a write. -/
theorem byte_off {m m' : Mem} {S : Addr} {rs : List Region} (hf : Frame rs m m') {q : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' S q, 1⟩ r) : m' (at' S q) = m (at' S q) := by
  have e := hf.bytes (R := ⟨at' S q, 1⟩) hd (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
  simpa using e

/-- The comparison of the scan: `a ⊕ b`, zero exactly when `a = b`. -/
theorem key_ok {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b).toNat < 2 ^ 31 ∧
      (BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b = 0 ↔ a = b) := by
  have e : (BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b).toNat = a ^^^ b := by
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [ha]),
      Nat.mod_eq_of_lt (by omega_using [hb])]
  refine ⟨by rw [e]; exact Nat.xor_lt_two_pow ha hb, ?_⟩
  show _ = 0#32 ↔ _
  rw [BitVec.xor_eq_zero_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [ha]),
      Nat.mod_eq_of_lt (by omega_using [hb])] at this
  · intro h; rw [h]

/-- A pointer `x` bytes into `scratch`, as an address. -/
theorem scr64 {S : BitVec 32} (hS : S.toNat + 65536 ≤ 2 ^ 32) {x : Nat} (hx : x < 65536) :
    (S + BitVec.ofNat 32 x).setWidth 64 = at' (S.setWidth 64) x :=
  Proof.MlKem.X86.ea_off (by omega_using [hS, hx])

theorem scr_toNat {S : BitVec 32} (hS : S.toNat + 65536 ≤ 2 ^ 32) {x : Nat} (hx : x < 65536) :
    (S + BitVec.ofNat 32 x).toNat = S.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x) (by omega_using [hx]),
    Nat.mod_eq_of_lt (by omega_using [hS, hx])]

/-- `edi·m + nodes`, a pointer into `scratch`. -/
theorem mul_add_ptr {S A : BitVec 32} {no i m : Nat} (hA : A = S + BitVec.ofNat 32 no) :
    BitVec.ofNat 32 i * BitVec.ofNat 32 m + A = S + BitVec.ofNat 32 (no + i * m) := by
  rw [hA, BitVec.ofNat_mul_ofNat, BitVec.add_comm, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The selected node is apart from the other variables of frame 4. -/
theorem sel_var (S : Addr) {n : Nat} (hn : n ≤ 32) {i : Nat} (hi : i ≤ 9) :
    Region.Disjoint ⟨at' S (Layout.oVar 4 i), 4⟩ ⟨at' S oSel, n⟩ :=
  Offset.disjoint _ (by rw [oVar4, oSel_eq]; omega_using [hi]) (by rw [oVar4]; omega_using [hi])
    (by rw [oSel_eq]; omega_using [hn])

/-- … and from the nodes' area. -/
theorem sel_NR (s₀ : State) {n : Nat} (hn : n ≤ 32) : Region.Disjoint (NR s₀) ⟨at' (SA s₀) oSel, n⟩ :=
  Offset.disjoint _ (by rw [oSel_eq]; omega_using [hn]) (by decide) (by rw [oSel_eq]; omega_using [hn])

theorem shr1 {x : Nat} (hx : x < 2 ^ 32) : BitVec.ofNat 32 x >>> 1 = BitVec.ofNat 32 (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega_using [hx]), Nat.shiftRight_eq_div_pow]

theorem getD_xorB {a b : List Byte} {j : Nat} (ha : j < a.length) (hb : j < b.length) :
    (xorB a b).getD j 0 = a.getD j 0 ^^^ b.getD j 0 := by
  simp [xorB, List.getD_eq_getElem?_getD, List.getElem?_zipWith, ha, hb]

/-- The number of nodes `k` heights up. -/
theorem up_length {p : Params} {stack : Nat} {s₀ : State} (hp : Pre p stack s₀) (base : Nat) {k : Nat}
    (hk : k ≤ heightsOf s₀) : (up p s₀ base k).length = cnt s₀ k := by
  rw [up, X86_64.Levels.length_upNodes, nodesAt, List.length_map, List.length_range, hp.cnt, Nat.pow_div hk (by decide)]

/-- Byte `j` of `pick`. -/
theorem getD_pick {n : Nat} {L : List (List Byte)} (first idx z j : Nat) :
    (pick n L first idx z).getD j 0 =
      if first ≤ idx / 2 ^ z ^^^ 1 ∧ idx / 2 ^ z ^^^ 1 < first + L.length then
        (L.getD ((idx / 2 ^ z ^^^ 1) - first) []).getD j 0 else 0 := by
  simp only [pick]
  split
  · rfl
  · exact Proof.SlhDsa.getD_toByte_zero n j

/-- The path's node of height `Z0 + k`, from the scan's selection. -/
theorem AuthAt.step {p : Params} {stack : Nat} {s₀ : State} (hp : Pre p stack s₀) {k : Nat}
    (hk : k < heightsOf s₀) {m m' : Mem} (h : AuthAt p s₀ m k) (hnodes : NodesAt p s₀ m k 0 (cnt s₀ k))
    (hnew : ∀ j < p.n, m' (AU s₀ + BitVec.ofNat 64 (k * p.n) + BitVec.ofNat 64 j) =
      selB p s₀ m k (cnt s₀ k) j ^^^ m (AU s₀ + BitVec.ofNat 64 (k * p.n) + BitVec.ofNat 64 j))
    (hrest : ∀ r, r ≠ k → r < heightsOf s₀ →
      bytesAt m' (AU s₀ + BitVec.ofNat 64 (r * p.n)) p.n = bytesAt m (AU s₀ + BitVec.ofNat 64 (r * p.n)) p.n) :
    AuthAt p s₀ m' (k + 1) := by
  refine ⟨fun cap idx base e₁ e₂ e₃ r hr => ?_, fun r h₁ h₂ => by rw [hrest r (by omega_using [h₁]) h₂]; exact h.2 r (by omega_using [h₁]) h₂⟩
  rcases Nat.lt_or_ge r k with hr' | hr'
  · rw [hrest r (by omega_using [hr']) (by omega_using [hr', hk])]; exact h.1 cap idx base e₁ e₂ e₃ r hr'
  obtain rfl : r = k := by omega_using [hr, hr']
  have hlen : (up p s₀ base r).length = cnt s₀ r := up_length hp base (by omega_using [hk])
  have hcap : cap / 2 ^ (Z0 s₀ + r) = capK s₀ r := by rw [capK, e₂, Nat.pow_add, Nat.div_div_eq_div_mul]
  have hsib : idx / 2 ^ (Z0 s₀ + r) ^^^ 1 = sibK s₀ r := by rw [sibK, e₃, Nat.pow_add, Nat.div_div_eq_div_mul]
  have hold : bytesAt m (AU s₀ + BitVec.ofNat 64 (r * p.n)) p.n = orig p s₀ r := h.2 r (Nat.le_refl _) hk
  have hl : ∀ i < cnt s₀ r, ((up p s₀ base r).getD i []).length = p.n := fun i hi => by
    rw [← hnodes base e₁ i (Nat.zero_le _) hi, length_bytesAt]
  have hpl : (pick p.n (up p s₀ base r) (cap / 2 ^ (Z0 s₀ + r)) idx (Z0 s₀ + r)).length = p.n := by
    simp only [pick]
    split
    · rename_i hc; exact hl _ (by rw [← hlen]; omega_using [hc])
    · exact Proof.SlhDsa.length_toByte 0 _
  refine bytesAt_eq (by rw [xorB, List.length_zipWith, ← hold, length_bytesAt, hpl, Nat.min_self]) fun j hj => ?_
  rw [hnew j hj, getD_xorB (by rw [← hold, length_bytesAt]; exact hj) (by rw [hpl]; exact hj), ← hold,
    getD_bytesAt _ _ hj, BitVec.xor_comm, getD_pick, hlen, hcap, hsib, selB]
  by_cases hc : capK s₀ r ≤ sibK s₀ r ∧ sibK s₀ r < capK s₀ r + cnt s₀ r
  · rw [ite_eq_left hc, ite_eq_left hc, ← hnodes base e₁ _ (Nat.zero_le _) (by omega_using [hc]),
      getD_bytesAt _ _ hj, add_add (ND s₀)]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-! ## `scanInit` -/

section
variable {p : Params} {stack : Nat}

theorem scanInit_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hs : 16 ≤ stack) {H k : Nat}
    (hk : k < H) :
    Piece (PreH p stack H) (Pub p stack) (HI p stack k) (SI p stack k 0) (.block (scanInit L)) := by
  obtain ⟨_, hct⟩ := scanInit_ct (L := L) (by rw [hL]; exact hn)
  refine pieceSse [.ebx] (fun s₀ t ⟨hp, hH⟩ ht => ?_) (fun s₀ s₀' t t' _ _ hpub a a' r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [a.core.ebx, a'.core.ebx, pub_ebx hpub]) hct
  have hc := ht.core
  have hfit := hp.scr_fit
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have e4 := n4 hn
  simp only [scanInit, var, List.cons_append, List.nil_append]
  refine wp_ldm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 0) hc.ebx
    (by rw [scr_addr hfit (by decide)]; exact hc.scrIn hp (by decide)) fun t₁ u₁ => ?_
  refine wp_xori fun t₂ u₂ => ?_
  refine wp_stm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 3)
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide), hc.ebx])
    (by rw [u₂.wr, u₁.wr, scr_addr hfit (by decide)]; exact hc.scrInW hp (by decide)) fun t₃ u₃ => ?_
  refine wp_movi fun t₄ u₄ => ?_
  have hb₄ : t₄.gpr .ebx = s₀.gpr .ebx := by
    rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hc.ebx]
  refine WP.block_append (WP.mono (wp_rangeMap (P := fun w t => t.gpr = t₄.gpr ∧ t.rd = t₄.rd ∧ t.wr = t₄.wr ∧
      (∀ j < 4 * w, t.mem (at' (SA s₀) (oSel + j)) = 0) ∧ Frame [⟨at' (SA s₀) oSel, p.n⟩] t₄.mem t.mem) (L.n / 4)
      ⟨rfl, rfl, rfl, fun j hj => absurd hj (by omega_using []), Frame.refl _ _⟩
      fun w hw t ⟨g, r, wr, z, f⟩ => ?_) fun t₅ ⟨g₅, r₅, w₅, z₅, f₅⟩ => ?_)
  · rw [hL] at hw
    have ha : addr (s₀.gpr .ebx) (oSel + 4 * w) = at' (SA s₀) oSel + BitVec.ofNat 64 (4 * w) := by
      rw [scr_addr hfit (by rw [oSel_eq]; omega_using [hw, hn32]), add_add]
    refine wp_stm (b := .ebx) (B := s₀.gpr .ebx) (o := oSel + 4 * w) (by rw [g, hb₄])
      (by rw [ha, wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, add_add]; exact hc.scrInW hp (by rw [oSel_eq]; omega_using [hw, hn32]))
      fun t' u' => WP.block_nil ⟨by rw [u'.gpr, g], by rw [u'.rd, r], by rw [u'.wr, wr], fun j hj => ?_, ?_⟩
    · rw [u'.mem, ha, ← at'_add, byte_write4 _ _ (by omega_using [hw, hn32]) (by omega_using [hj, hn32, hw]), g, u₄.gpr]
      split
      · simp
      · rename_i h; rw [at'_add]; exact z j (by omega_using [h, hj])
    · rw [u'.mem, ha]
      exact f.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hw, hn32]) (by omega_using [hw, hn32]))
  refine wp_movi fun t₆ u₆ => WP.block_nil ?_
  -- what the block changed: variable 3 and the selected node
  have hv3 : Frame [⟨at' (SA s₀) (Layout.oVar 4 3), 4⟩] t.mem t₄.mem := by
    rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem, scr_addr hfit (by decide)]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hm₆ : t₆.mem = t₅.mem := u₆.mem
  have hfr : Frame [⟨at' (SA s₀) (Layout.oVar 4 3), 4⟩, ⟨at' (SA s₀) oSel, p.n⟩] t.mem t₆.mem := by
    rw [hm₆]; exact frame2 hv3 f₅
  have hd : ∀ (X : Region), Region.Disjoint X ⟨at' (SA s₀) (Layout.oVar 4 3), 4⟩ →
      Region.Disjoint X ⟨at' (SA s₀) oSel, p.n⟩ → ∀ r ∈ [(⟨at' (SA s₀) (Layout.oVar 4 3), 4⟩ : Region),
        ⟨at' (SA s₀) oSel, p.n⟩], Region.Disjoint X r := fun X h₁ h₂ r hr => by
    rcases List.mem_cons.mp hr with h | h
    · rw [h]; exact h₁
    · rw [List.mem_singleton.mp h]; exact h₂
  have hreg : ∀ g, g ≠ .eax → g ≠ .edi → t₆.gpr g = t.gpr g := fun g h₁ h₂ => by
    rw [u₆.other _ h₂, g₅, u₄.other _ h₁, u₃.gpr, u₂.other _ h₁, u₁.other _ h₁]
  have hHk : k ≤ heightsOf s₀ := by rw [hH]; omega_using [hk]
  refine ⟨⟨hc.next (by rw [hreg _ (by decide) (by decide)]) (by rw [hreg _ (by decide) (by decide)])
      (by rw [u₆.rd, r₅, u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₆.wr, w₅, u₄.wr, u₃.wr, u₂.wr, u₁.wr]) hfr
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact sub_f4 (by rw [oVar4]; omega_using []) (by rw [oVar4]; omega_using [])
        · exact sub_f4 (by rw [oSel_eq]; omega_using []) (by rw [oSel_eq]; omega_using [hn32])),
      by rw [hreg _ (by decide) (by decide)]; exact ht.esi,
      ht.vars.frame hfr fun i hi => hd _ ?_ ?_,
      ht.nodes.frame hp (by simp only [cnt, Cn, hp.cnt]; exact Nat.le_add_right_of_le (Nat.pow_le_pow_right
        (by decide) (Nat.sub_le _ _))) hfr (hd _ (Offset.disjoint _ (by rw [oVar4]; omega_using []) (by decide)
          (by decide)) (Offset.disjoint _ (by rw [oSel_eq]; omega_using [hn32]) (by decide)
            (by rw [oSel_eq]; omega_using [hn32]))),
      ht.auth.frame hp hHk hfr (hd _ (hp.scr_disj hs (by decide)).1.symm
        (hp.scr_disj hs (by rw [oSel_eq, show Layout.oSigTmp = 32160 from rfl]; omega_using [hn32])).1.symm)⟩,
    by rw [u₆.gpr]; rfl, ?_, fun j hj => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    exact Offset.disjoint _ (by rw [oVar4, oVar4]; omega_using [hi]) (by rw [oVar4]; omega_using [hi]) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    exact Offset.disjoint _ (by rw [oVar4, oSel_eq]; omega_using [hi]) (by rw [oVar4]; omega_using [hi])
      (by rw [oSel_eq]; omega_using [hn32])
  · -- variable 3
    have hk0 : V s₀ 0 / 2 ^ k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by have := hp.v0; omega_using [this])
    show t₆.mem.readW (at' (SA s₀) (Layout.oVar 4 3)) 32 = _
    rw [hm₆, readW_off (o := Layout.oVar 4 3) f₅ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint _ (by rw [oVar4, oSel_eq]; omega_using []) (by decide) (by rw [oSel_eq]; omega_using [hn32])),
      u₄.mem, u₃.mem, scr_addr hfit (o := Layout.oVar 4 3) (by decide), Mem.readW_writeW_self32, u₂.gpr, u₁.gpr,
      scr_addr hfit (o := Layout.oVar 4 0) (by decide),
      show t.mem.readW (at' (SA s₀) (Layout.oVar 4 0)) 32 = _ from ht.vars.1, ofNat_xor1 hk0]
  · rw [selB, ite_eq_right (fun h => by have := h.1; have := h.2; omega), hm₆]
    exact z₅ j (by rw [hL, e4]; exact hj)

/-- Pass `i` of the scan. -/
theorem scanStep_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hs : 16 ≤ stack) {H k i : Nat}
    (hk : k < H) (hi : i < 2 ^ (H - k)) :
    Piece (PreH p stack H) (Pub p stack) (SI p stack k i)
      (fun s₀ s => SI p stack k (i + 1) s₀ s ∧ isa.eval .ne s = some (decide (i + 1 < 2 ^ (H - k))))
      (.block (scanBody L)) := by
  rw [scanBody_eq]
  refine Piece.taint2 [.ebx, .esp] [.ebx, .edx]
    (fun s₀ s => s.gpr .ebx = s₀.gpr .ebx ∧ s.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 (noOf s₀ + i * p.n))
    (fun s₀ t ⟨hp, hH⟩ ht => ?_)
    (fun s₀ s₀' t t' _ _ hpub a a' r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [a.core.ebx, a'.core.ebx, pub_ebx hpub]
      · rw [a.core.esp, a'.core.esp, pub_E1 hpub])
    (fun s₀ s₀' t t' _ _ hpub a a' r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [a.1, a'.1, pub_ebx hpub]
      · rw [a.2, a'.2, pub_ebx hpub, pub_noOf hpub])
    (scanA_ct (by rw [hL]; exact hn)) (scanB_ct (by rw [hL]; exact hn))
  have hc := ht.core
  have hfit := hp.scr_fit
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have e4 := n4 hn
  obtain ⟨hno, hno₁, hno₂⟩ := hp.no
  have hcn : 2 ^ (H - k) ≤ Cn s₀ := by rw [hp.cnt, hH]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hin : (i + 1) * p.n ≤ (Cn s₀ + 8) * p.n := Nat.mul_le_mul_right _ (by omega_using [hi, hcn])
  rw [Nat.add_mul, Nat.one_mul] at hin
  have hcap : capK s₀ k + i < 2 ^ 31 := by
    have := hp.v5; have : capK s₀ k ≤ V s₀ 5 := Nat.div_le_self _ _; omega_using [hi, hcn, this, hp.v5]
  have hsib : sibK s₀ k < 2 ^ 31 :=
    Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp.v0) (by decide)
  obtain ⟨hkey, hkey'⟩ := key_ok hcap hsib
  simp only [scanA, var, aNodes, Impl.SlhDsa.X86.argAt, Impl.SlhDsa.X86.mulN, List.cons_append, List.nil_append]
  refine wp_ldm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 5) hc.ebx
    (by rw [scr_addr hfit (by decide)]; exact hc.scrIn hp (by decide)) fun t₁ u₁ => ?_
  refine wp_add fun t₂ u₂ _ => ?_
  refine wp_xorm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 3)
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide), hc.ebx])
    (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr, scr_addr hfit (by decide)]; exact hc.scrIn hp (by decide)) fun t₃ u₃ => ?_
  refine wp_subi fun t₄ u₄ _ _ => ?_
  refine wp_shr (n := 31) ⟨by decide, by decide⟩ fun t₅ u₅ _ => ?_
  refine wp_movi fun t₆ u₆ => ?_
  refine wp_sub fun t₇ u₇ _ => ?_
  refine wp_mov fun t₈ u₈ => ?_
  refine wp_imul3 fun t₉ u₉ => ?_
  have esp₉ : t₉.gpr .esp = t.gpr .esp := by
    rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide)]
  have hm₉ : t₉.mem = t.mem := by
    rw [u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hrd₉ : t₉.rd = t.rd := by rw [u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  have hwr₉ : t₉.wr = t.wr := by rw [u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  refine wp_addm (b := .esp) (B := t.gpr .esp) (o := 20 + 4 * 0) esp₉
    (by rw [hrd₉, hwr₉]; exact hc.argIn hp (by decide)) fun t₁₀ u₁₀ => WP.block_nil ?_
  -- the registers the rest reads
  have hreg : ∀ g, g ≠ .eax → g ≠ .ecx → g ≠ .edx → t₁₀.gpr g = t.gpr g := fun g h₁ h₂ h₃ => by
    rw [u₁₀.other _ h₃, u₉.other _ h₃, u₈.other _ h₃, u₇.other _ h₂, u₆.other _ h₂, u₅.other _ h₁, u₄.other _ h₁,
      u₃.other _ h₁, u₂.other _ h₁, u₁.other _ h₁]
  have hm₁₀ : t₁₀.mem = t.mem := by rw [u₁₀.mem, hm₉]
  have hA : arg s₀ 0 = s₀.gpr .ebx + BitVec.ofNat 32 (noOf s₀) :=
    scr_ptr hfit (by omega_using [hno₂]) (by rw [← hno])
  have hedx : t₁₀.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 (noOf s₀ + i * p.n) := by
    rw [u₁₀.gpr, u₉.gpr, u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), ht.edi,
      hm₉, hc.arg hp hn32 hs (i := 0) (by decide), hL]
    exact mul_add_ptr hA
  refine ⟨⟨by rw [hreg _ (by decide) (by decide) (by decide), hc.ebx], hedx⟩, ?_⟩
  have hx : t₃.gpr .eax = BitVec.ofNat 32 (capK s₀ k + i) ^^^ BitVec.ofNat 32 (sibK s₀ k) := by
    rw [u₃.gpr, u₂.gpr, u₂.mem, u₁.gpr, u₁.mem, u₁.other .edi (by decide), ht.edi,
      scr_addr hfit (o := Layout.oVar 4 5) (by decide), scr_addr hfit (o := Layout.oVar 4 3) (by decide),
      show t.mem.readW (at' (SA s₀) (Layout.oVar 4 5)) 32 = _ from ht.vars.2.1,
      show t.mem.readW (at' (SA s₀) (Layout.oVar 4 3)) 32 = _ from ht.v3, BitVec.ofNat_add_ofNat]
  have hmask : t₁₀.gpr .ecx = if capK s₀ k + i = sibK s₀ k then BitVec.allOnes 32 else 0 := by
    rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, u₆.gpr,
      u₆.other _ (by decide), u₅.gpr, u₄.gpr, hx, mask_eq hkey]
    by_cases h : capK s₀ k + i = sibK s₀ k
    · rw [ite_eq_left (hkey'.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun e => h (hkey'.mp e)), ite_eq_right h]
  have hrd₁₀ : t₁₀.rd = t.rd := by rw [u₁₀.rd, hrd₉]
  have hwr₁₀ : t₁₀.wr = t.wr := by rw [u₁₀.wr, hwr₉]
  have hnd : noOf s₀ + i * p.n + p.n < 65536 := by omega_using [hin, hno₂]
  simp only [scanB]
  refine WP.block_append (WP.mono (maskXor_ok (c := capK s₀ k + i = sibK s₀ k)
    (Nd := s₀.gpr .ebx + BitVec.ofNat 32 (noOf s₀ + i * p.n)) (Sb := s₀.gpr .ebx) (o := oSel) (L.n / 4) t₁₀ hedx
    (by rw [hreg _ (by decide) (by decide) (by decide), hc.ebx]) hmask
    (by rw [scr_toNat hfit (by omega_using [hnd]), hL, e4]; omega_using [hfit, hnd])
    (by rw [hL, e4, oSel_eq]; omega_using [hfit, hn32])
    (by rw [hrd₁₀, hwr₁₀, scr64 hfit (by omega_using [hnd]), hL, e4]; exact hc.scrR hp (by omega_using [hnd]))
    (by rw [hwr₁₀, hL, e4]; exact hc.scrW hp (by rw [oSel_eq]; omega_using [hn32]))
    (by rw [scr64 hfit (by omega_using [hnd]), hL, e4]
        exact Offset.disjoint _ (by rw [oSel_eq]; omega_using [hno₁, hn32]) (by omega_using [hnd])
          (by rw [oSel_eq]; omega_using [hn32])))
    fun t₁₁ ⟨g₁₁, r₁₁, w₁₁, c₁₁, f₁₁⟩ => ?_)
  refine wp_addi fun t₁₂ u₁₂ => wp_cmp fun t₁₃ u₁₃ _ z₁₃ => WP.block_nil ⟨?_, ?_⟩
  · have hm₁₃ : t₁₃.mem = t₁₁.mem := by rw [u₁₃.mem, u₁₂.mem]
    rw [hL, e4] at f₁₁ c₁₁
    have hfr : Frame [⟨at' (SA s₀) oSel, p.n⟩] t.mem t₁₃.mem := by rw [hm₁₃, ← hm₁₀]; exact f₁₁
    have hreg₁₃ : ∀ g, g ≠ .eax → g ≠ .ecx → g ≠ .edx → g ≠ .edi → t₁₃.gpr g = t.gpr g := fun g h₁ h₂ h₃ h₄ => by
      rw [u₁₃.gpr, u₁₂.other _ h₄, g₁₁ _ h₁, hreg _ h₁ h₂ h₃]
    have hd1 : ∀ X : Region, Region.Disjoint X ⟨at' (SA s₀) oSel, p.n⟩ →
        ∀ r ∈ [(⟨at' (SA s₀) oSel, p.n⟩ : Region)], Region.Disjoint X r := fun X h r hr => by
      rw [List.mem_singleton.mp hr]; exact h
    have hHk : k ≤ heightsOf s₀ := by rw [hH]; omega_using [hk]
    have hnodes : ∀ x, x < (Cn s₀ + 8) * p.n → t₁₁.mem (ND s₀ + BitVec.ofNat 64 x) = t.mem (ND s₀ + BitVec.ofNat 64 x) :=
      fun x hx => by
        rw [hno, at'_add, ← hm₁₃]
        exact byte_off hfr fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (by rw [oSel_eq]; omega_using [hno₁, hn32]) (by omega_using [hx, hno₂])
            (by rw [oSel_eq]; omega_using [hn32])
    refine ⟨⟨hc.next (by rw [hreg₁₃ _ (by decide) (by decide) (by decide) (by decide)])
        (by rw [hreg₁₃ _ (by decide) (by decide) (by decide) (by decide)])
        (by rw [u₁₃.rd, u₁₂.rd, r₁₁, hrd₁₀]) (by rw [u₁₃.wr, u₁₂.wr, w₁₁, hwr₁₀]) hfr
        (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact sub_f4 (by rw [oSel_eq]; omega_using []) (by rw [oSel_eq]; omega_using [hn32])),
        by rw [hreg₁₃ _ (by decide) (by decide) (by decide) (by decide)]; exact ht.esi,
        ht.vars.frame hfr fun i hi => hd1 _ (sel_var _ hn32 (by simp at hi; omega_using [hi])),
        ht.nodes.frame hp (by simp only [cnt, Cn, hp.cnt]; exact Nat.le_add_right_of_le (Nat.pow_le_pow_right
          (by decide) (Nat.sub_le _ _))) hfr (hd1 _ (sel_NR s₀ hn32)),
        ht.auth.frame hp hHk hfr (hd1 _
          (hp.scr_disj hs (by rw [oSel_eq, show Layout.oSigTmp = 32160 from rfl]; omega_using [hn32])).1.symm)⟩,
      by rw [u₁₃.gpr, u₁₂.gpr, g₁₁ _ (by decide), hreg _ (by decide) (by decide) (by decide), ht.edi,
        show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.ofNat_add_ofNat], ?_, fun j hj => ?_⟩
    · show t₁₃.mem.readW (at' (SA s₀) (Layout.oVar 4 3)) 32 = _
      rw [readW_off hfr fun r hr => by rw [List.mem_singleton.mp hr]; exact sel_var _ hn32 (by decide)]
      exact ht.v3
    · obtain c := c₁₁ j hj
      rw [scr64 hfit (by omega_using [hnd]), add_add, add_add] at c
      rw [hm₁₃, show at' (SA s₀) (oSel + j) = (s₀.gpr .ebx).setWidth 64 + BitVec.ofNat 64 (oSel + j) from rfl, c,
        hm₁₀, show (s₀.gpr .ebx).setWidth 64 + BitVec.ofNat 64 (oSel + j) = at' (SA s₀) (oSel + j) from rfl,
        ht.sel j hj, selB, selB]
      by_cases hP : capK s₀ k + i = sibK s₀ k
      · rw [ite_eq_left hP, ite_eq_right (fun h => by have := h.2; omega_using [this, hP]),
          ite_eq_left ⟨by omega_using [hP], by omega_using [hP]⟩, xor0,
          show sibK s₀ k - capK s₀ k = i by omega_using [hP], hnodes _ (by omega_using [hin, hj]), hno, at'_add,
          show noOf s₀ + (i * p.n + j) = noOf s₀ + i * p.n + j by omega_using []]
      · rw [ite_eq_right hP, zxor]
        by_cases hQ : capK s₀ k ≤ sibK s₀ k ∧ sibK s₀ k < capK s₀ k + i
        · rw [ite_eq_left hQ, ite_eq_left ⟨hQ.1, by omega_using [hQ.2]⟩]
          have : sibK s₀ k - capK s₀ k < i := by omega_using [hQ.1, hQ.2]
          have hx : (sibK s₀ k - capK s₀ k) * p.n + j < (Cn s₀ + 8) * p.n := by
            have := Nat.mul_le_mul_right p.n (show sibK s₀ k - capK s₀ k + 1 ≤ i by omega_using [this])
            rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this, hin, hj]
          rw [hnodes _ hx]
        · rw [ite_eq_right hQ, ite_eq_right (fun h => hQ ⟨h.1, by omega_using [h.2, hP]⟩)]
  · have h14 : 2 ^ (H - k) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by have := hp.hz; omega_using [this, hH])
    show t₁₃.zf.map (!·) = _
    rw [z₁₃, u₁₂.gpr, u₁₂.other _ (by decide), g₁₁ _ (by decide), g₁₁ _ (by decide),
      hreg _ (by decide) (by decide) (by decide), hreg _ (by decide) (by decide) (by decide), ht.edi, ht.esi,
      show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.ofNat_add_ofNat,
      show cnt s₀ k = 2 ^ (H - k) by simp only [cnt, hH], sub_beq (by omega_using [hi, h14]) (by omega_using [h14])]
    simp only [Option.map_some, Option.some.injEq]
    by_cases h : i + 1 = 2 ^ (H - k)
    · rw [decide_eq_true h, decide_eq_false (by omega_using [h])]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega_using [h, hi])]; rfl

/-- `halve`: the selected node XORed into the path's, the number of nodes
halved, and the level from node 0. -/
theorem halve_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hs : 16 ≤ stack) {H k : Nat}
    (hk : k < H) :
    Piece (PreH p stack H) (Pub p stack) (SI p stack k (2 ^ (H - k))) (LI p stack k 0) (.block (halve L)) := by
  rw [halve_eq]
  refine Piece.taint2 [.esp, .ebx] [.ebx, .edx]
    (fun s₀ s => s.gpr .ebx = s₀.gpr .ebx ∧ s.gpr .edx = arg s₀ 3 + BitVec.ofNat 32 (k * p.n))
    (fun s₀ t ⟨hp, hH⟩ ht => ?_)
    (fun s₀ s₀' t t' _ _ hpub a a' r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [a.core.esp, a'.core.esp, pub_E1 hpub]
      · rw [a.core.ebx, a'.core.ebx, pub_ebx hpub])
    (fun s₀ s₀' t t' _ _ hpub a a' r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [a.1, a'.1, pub_ebx hpub]
      · rw [a.2, a'.2, pub_arg3 hpub])
    (halveA_ct (by rw [hL]; exact hn)) (halveB_ct (by rw [hL]; exact hn))
  have hc := ht.core
  have hfit := hp.scr_fit
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have e4 := n4 hn
  have hAU := hp.au_fit
  have hkh : k < heightsOf s₀ := by rw [hH]; exact hk
  have hkn : k * p.n + p.n ≤ heightsOf s₀ * p.n := by
    have := Nat.mul_le_mul_right p.n (show k + 1 ≤ heightsOf s₀ by omega_using [hkh])
    rwa [Nat.add_mul, Nat.one_mul] at this
  simp only [halveA, var, aZ0, aAuth, Impl.SlhDsa.X86.argAt, Impl.SlhDsa.X86.mulN, List.cons_append, List.nil_append]
  refine wp_ldm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 1) hc.ebx
    (by rw [scr_addr hfit (by decide)]; exact hc.scrIn hp (by rw [oVar4]; omega_using [])) fun t₁ u₁ => ?_
  refine wp_subm (b := .esp) (B := t.gpr .esp) (o := 20 + 4 * 2) (u₁.other _ (by decide))
    (by rw [u₁.rd, u₁.wr]; exact hc.argIn hp (by decide)) fun t₂ u₂ => ?_
  refine wp_imul3 fun t₃ u₃ => ?_
  refine wp_addm (b := .esp) (B := t.gpr .esp) (o := 20 + 4 * 3)
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact hc.argIn hp (by decide)) fun t₄ u₄ => WP.block_nil ?_
  have hreg : ∀ g, g ≠ .edx → t₄.gpr g = t.gpr g := fun g h => by
    rw [u₄.other _ h, u₃.other _ h, u₂.other _ h, u₁.other _ h]
  have hm₄ : t₄.mem = t.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have ha2 : arg s₀ 2 = BitVec.ofNat 32 (Z0 s₀) := by rw [Z0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hedx : t₄.gpr .edx = arg s₀ 3 + BitVec.ofNat 32 (k * p.n) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, u₁.gpr, u₃.mem, u₂.mem, u₁.mem, hc.arg hp hn32 hs (by decide),
      hc.arg hp hn32 hs (by decide), scr_addr hfit (o := Layout.oVar 4 1) (by decide),
      show t.mem.readW (at' (SA s₀) (Layout.oVar 4 1)) 32 = _ from ht.vars.2.2.2.2.2, ha2, sub_ofNat (by omega_using []),
      show Z0 s₀ + k - Z0 s₀ = k by omega_using [], hL, BitVec.ofNat_mul_ofNat, BitVec.add_comm]
  refine ⟨⟨by rw [hreg _ (by decide), hc.ebx], hedx⟩, ?_⟩
  have hA64 : (arg s₀ 3 + BitVec.ofNat 32 (k * p.n)).setWidth 64 = AU s₀ + BitVec.ofNat 64 (k * p.n) :=
    Proof.MlKem.X86.ea_off (by omega_using [hAU, hkn, hn])
  have hAd : Region.Disjoint ⟨AU s₀ + BitVec.ofNat 64 (k * p.n), p.n⟩ ⟨at' (SA s₀) oSel, p.n⟩ :=
    (hp.regs.out_scr.sub_left (Offset.sub_base _ hkn)).sub_right
      (Offset.sub_base _ (by rw [oSel_eq, show Layout.oSigTmp = 32160 from rfl]; omega_using [hn32]))
  simp only [halveB]
  refine WP.block_append (WP.mono (xorInto_ok (Au := arg s₀ 3 + BitVec.ofNat 32 (k * p.n)) (Sb := s₀.gpr .ebx)
    (o := oSel) (L.n / 4) t₄ hedx (by rw [hreg _ (by decide), hc.ebx])
    (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k * p.n) (by omega_using [hAU, hkn, hn]),
        Nat.mod_eq_of_lt (by omega_using [hAU, hkn, hn]), hL, e4]
      omega_using [hAU, hkn, hn])
    (by rw [hL, e4, oSel_eq]; omega_using [hfit, hn32])
    (by
      rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr, hA64, hL, e4]
      exact ⟨_, hc.auth_wr hp, Offset.contains_base _ hkn (by omega_using [hkn, hAU])⟩)
    (by
      rw [u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr, hL, e4]
      exact hc.scrR hp (by rw [oSel_eq]; omega_using [hn32]))
    (by rw [hA64, hL, e4]; exact hAd))
    fun t₅ ⟨g₅, r₅, w₅, c₅, f₅⟩ => ?_)
  refine wp_shr (n := 1) ⟨by decide, by decide⟩ fun t₆ u₆ _ => wp_movi fun t₇ u₇ => WP.block_nil ?_
  rw [hL, e4, hA64] at f₅ c₅
  have hm₇ : t₇.mem = t₅.mem := by rw [u₇.mem, u₆.mem]
  have hfr : Frame [⟨AU s₀ + BitVec.ofNat 64 (k * p.n), p.n⟩] t.mem t₇.mem := by rw [hm₇, ← hm₄]; exact f₅
  have hreg₇ : ∀ g, g ≠ .edx → g ≠ .esi → g ≠ .edi → g ≠ .eax → t₇.gpr g = t.gpr g := fun g h₁ h₂ h₃ h₄ => by
    rw [u₇.other _ h₃, u₆.other _ h₂, g₅ _ h₄, hreg _ h₁]
  have hd1 : ∀ X : Region, Region.Disjoint X ⟨AU s₀ + BitVec.ofNat 64 (k * p.n), p.n⟩ →
      ∀ r ∈ [(⟨AU s₀ + BitVec.ofNat 64 (k * p.n), p.n⟩ : Region)], Region.Disjoint X r := fun X h r hr => by
    rw [List.mem_singleton.mp hr]; exact h
  have hAsub : Region.Sub ⟨AU s₀ + BitVec.ofNat 64 (k * p.n), p.n⟩ ⟨AU s₀, heightsOf s₀ * p.n⟩ := Offset.sub_base _ hkn
  have hc14 : cnt s₀ k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
    (show heightsOf s₀ - k ≤ 14 by have := hp.hz; omega_using [this])) (by decide)
  refine ⟨hc.next (by rw [hreg₇ _ (by decide) (by decide) (by decide) (by decide)])
      (by rw [hreg₇ _ (by decide) (by decide) (by decide) (by decide)])
      (by rw [u₇.rd, u₆.rd, r₅, u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₇.wr, u₆.wr, w₅, u₄.wr, u₃.wr, u₂.wr, u₁.wr]) hfr
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, wr_auth, hAsub⟩),
    by rw [u₇.other _ (by decide), u₆.gpr, g₅ _ (by decide), hreg _ (by decide), ht.esi, shr1 hc14],
    by rw [u₇.gpr]; rfl,
    ht.vars.frame hfr fun i hi => hd1 _ ((hp.scr_disj hs (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rw [oVar4, show Layout.oSigTmp = 32160 from rfl]; omega_using [hi])).1.sub_right hAsub),
    ?_, fun _ _ _ _ h => absurd h (by simp), ?_⟩
  · have hcnt : cnt s₀ k = 2 ^ (H - k) := by simp only [cnt, hH]
    refine ht.auth.step hp hkh ht.nodes (fun j hj => ?_) (fun r hr hrh => ?_)
    · rw [hm₇, c₅ j hj, hm₄, add_add ((s₀.gpr .ebx).setWidth 64),
        show (s₀.gpr .ebx).setWidth 64 + BitVec.ofNat 64 (oSel + j) = at' (SA s₀) (oSel + j) from rfl, ht.sel j hj,
        hcnt]
    · have hrn : r * p.n + p.n ≤ heightsOf s₀ * p.n := by
        have := Nat.mul_le_mul_right p.n (show r + 1 ≤ heightsOf s₀ by omega_using [hrh])
        rwa [Nat.add_mul, Nat.one_mul] at this
      have hsep : r * p.n + p.n ≤ k * p.n ∨ k * p.n + p.n ≤ r * p.n := by
        rcases Nat.lt_or_gt_of_ne hr with h | h
        · left; have := Nat.mul_le_mul_right p.n (show r + 1 ≤ k by omega_using [h])
          rwa [Nat.add_mul, Nat.one_mul] at this
        · right; have := Nat.mul_le_mul_right p.n (show k + 1 ≤ r by omega_using [h])
          rwa [Nat.add_mul, Nat.one_mul] at this
      refine bytesAt_congr fun j hj => ?_
      exact hfr.bytes (R := ⟨AU s₀ + BitVec.ofNat 64 (r * p.n), p.n⟩) (fun x hx => by
          rw [List.mem_singleton.mp hx]
          exact Offset.disjoint _ hsep (by omega_using [hrn, hAU]) (by omega_using [hkn, hAU]))
        (show p.n ≤ 2 ^ 64 by omega_using [hn32]) hj
  · exact ht.nodes.frame hp (by simp only [cnt, Cn, hp.cnt]; exact Nat.le_add_right_of_le (Nat.pow_le_pow_right
      (by decide) (Nat.sub_le _ _))) hfr (hd1 _ ((hp.regs.out_scr.sub_right (Offset.sub_base _ (by
        rw [show Layout.oSigTmp = 32160 from rfl]; omega_using []))).symm.sub_right hAsub))

/-- The scan of height `Z0 + k`. -/
theorem scan_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hs : 16 ≤ stack) {H k : Nat}
    (hk : k < H) :
    Piece (PreH p stack H) (Pub p stack) (SI p stack k 0) (SI p stack k (2 ^ (H - k)))
      (.loop (.block (scanBody L)) .ne) :=
  Piece.loop (fun i => SI p stack k i) (Nat.two_pow_pos _) fun _ hi => scanStep_piece hL hn hs hk hi

end

end VG.Proof.SlhDsa.X86.Levels
