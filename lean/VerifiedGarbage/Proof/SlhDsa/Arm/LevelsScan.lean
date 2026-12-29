module

public import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsBase
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

-- separate module: the scan, built in parallel with the groups' module.

/-!
# SLH-DSA on ARMv7: `levels`, the scan of a height

As on AArch64 (`Proof/SlhDsa/AArch64/LevelsScan.lean`): one pass of
`scanBody`, node `i` of the height XORed into the authentication path's node
if its index in its tree, `⌊capBase / 2^z⌋ + i`, is the sibling's
(`scanBody_ok`; the words by `Blocks.xorWords_ok`, under the mask of
`maskZero`), and the scan of a height (`scan_ok`), as `pick` (`scan_pick`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Levels

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm

/-! ## One pass of the scan -/

/-- The value whose zero `scanBody`'s mask tests. -/
theorem scan_key {A V i : Nat} (hA : A < 2 ^ 30) (hV : V < 2 ^ 31) (hi : i < 2 ^ 30) :
    ((BitVec.ofNat 32 A + BitVec.ofNat 32 i) ^^^ BitVec.ofNat 32 V).toNat < 2 ^ 31 ∧
      (((BitVec.ofNat 32 A + BitVec.ofNat 32 i) ^^^ BitVec.ofNat 32 V) = 0 ↔ A + i = V) := by
  have e : (BitVec.ofNat 32 A + BitVec.ofNat 32 i).toNat = A + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := A) (by omega_using [hA]),
      Nat.mod_eq_of_lt (a := i) (by omega_using [hi]), Nat.mod_eq_of_lt (by omega_using [hA, hi])]
  have eV : (BitVec.ofNat 32 V).toNat = V := by rw [BitVec.toNat_ofNat]; omega_using [hV]
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_xor, e, eV]
    exact Nat.xor_lt_two_pow (n := 31) (by omega_using [hi, hA]) hV
  · show _ = 0#32 ↔ _
    rw [BitVec.xor_eq_zero_iff]
    exact ⟨fun h => by rw [← e, h, eV], fun h => BitVec.eq_of_toNat_eq (by rw [e, eV, h])⟩

theorem scanBody_eq (L : Layout) : Tree.scanBody L =
    ([.dp .add .r1 .r5 (.reg .r9), .dp .eor .r1 .r1 (.reg .r3)] : List Instr) ++ maskZero .r1 ++
      ((List.range (L.n / 4)).flatMap fun w => xorWord .r6 .r0 .r2 .r1 (4 * w) (4 * w)) ++
      ([.dp .add .r0 .r0 (.imm (BitVec.ofNat 32 L.n)), .dp .add .r9 .r9 (.imm 1), .cmp .r9 (.reg .r8)] : List Instr) :=
  rfl

/-- What the scan changes of the registers. -/
abbrev SR : List Reg := [.r0, .r1, .r2, .r9, .r12]

theorem nt' {g : Reg} (hg : g ∉ SR) (r : Reg) (hr : r ∈ SR := by decide) : g ≠ r := fun e => hg (e ▸ hr)

theorem xor_ite (b : Bool) (d x : Byte) : (if b then d ^^^ x else d) = (if b then x else 0) ^^^ d := by
  cases b
  · simp
  · simp only [ite_true]; exact BitVec.xor_comm _ _

/-- One pass of the scan, from node `i` of `c` at `X` (`r0`), the path's node
at `AP` (`r6`), the sibling `V` in `r3`, and `⌊capBase / 2^z⌋ = A` in `r5`. -/
theorem scanBody_ok {p : Params} (hz : NFam p) {X AP : BitVec 32} {i c A V : Nat} {t : State}
    (h0 : t.gpr .r0 = X) (h6 : t.gpr .r6 = AP)
    (h8 : t.gpr .r8 = BitVec.ofNat 32 c) (h9 : t.gpr .r9 = BitVec.ofNat 32 i)
    (h11 : t.gpr .r5 = BitVec.ofNat 32 A) (h3 : t.gpr .r3 = BitVec.ofNat 32 V)
    (hic : i < c) (hc : c ≤ 2 ^ 14) (hA : A < 2 ^ 30) (hV : V < 2 ^ 31)
    (hX : X.toNat + p.n ≤ 2 ^ 32) (hAP : AP.toNat + p.n ≤ 2 ^ 32)
    (hnd : InRegions (t.rd ++ t.wr) (State.addr X) p.n) (hau : InRegions t.wr (State.addr AP) p.n)
    (hdis : Region.Disjoint ⟨State.addr AP, p.n⟩ ⟨State.addr X, p.n⟩) :
    WP isa (.block (Tree.scanBody ⟨p.n, p.len⟩)) t fun t' =>
      (∀ g ∉ SR, t'.gpr g = t.gpr g) ∧ t'.sp = t.sp ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
      t'.gpr .r9 = BitVec.ofNat 32 (i + 1) ∧ t'.gpr .r0 = X + BitVec.ofNat 32 p.n ∧
      t'.z = decide (i + 1 = c) ∧
      (∀ j < p.n, t'.mem (State.addr AP + BitVec.ofNat 64 j) =
        (if A + i = V then t.mem (State.addr X + BitVec.ofNat 64 j) else 0) ^^^ t.mem (State.addr AP + BitVec.ofNat 64 j)) ∧
      Frame [⟨State.addr AP, p.n⟩] t.mem t'.mem := by
  have hn := hz.n32
  have e4 : 4 * (p.n / 4) = p.n := by have := hz.n8; omega_using [this]
  obtain ⟨hk31, hkey⟩ := scan_key hA hV (show i < 2 ^ 30 by omega_using [hic, hc])
  rw [scanBody_eq]
  simp only [List.cons_append, List.append_assoc]
  refine wp_dp (eval_reg _ _) fun s₁ u₁ => wp_dp (eval_reg _ _) fun s₂ u₂ => ?_
  have a2 : s₂.gpr .r1 = (BitVec.ofNat 32 A + BitVec.ofNat 32 i) ^^^ BitVec.ofNat 32 V := by
    rw [u₂.gpr]; simp only [dpAp]; rw [u₁.gpr, u₁.other _ (by decide), h11]; simp only [dpAp]; rw [h9, h3]
  refine maskZero_ok (by rw [a2]; exact hk31) fun s₃ u₃ => ?_
  have hg₃ : ∀ g, g ≠ .r1 → s₃.gpr g = t.gpr g := fun g h => by rw [u₃.other _ h, u₂.other _ h, u₁.other _ h]
  have hk₃ : Keep t s₃ := (upd_keep u₁).trans ((upd_keep u₂).trans (upd_keep u₃))
  have hm₃ : s₃.mem = t.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have hmask : s₃.gpr .r1 = if decide (A + i = V) then BitVec.allOnes 32 else 0 := by
    rw [u₃.gpr, a2]
    by_cases hc' : A + i = V
    · rw [ite_eq_left (hkey.mpr hc'), decide_eq_true hc']; rfl
    · rw [ite_eq_right (fun h => hc' (hkey.mp h)), decide_eq_false hc']; rfl
  have g0 : s₃.gpr .r0 = X := by rw [hg₃ _ (by decide), h0]
  have g6 : s₃.gpr .r6 = AP := by rw [hg₃ _ (by decide), h6]
  refine WP.block_append (WP.mono (xorWords_ok (s := s₃) (dst := .r6) (src := .r0) (ty := .r2) (m := .r1)
    (b := decide (A + i = V)) (o₁ := fun w => 4 * w) (o₂ := fun w => 4 * w) (d₁ := 0) (d₂ := 0) (W := p.n / 4)
    (by decide) hmask (fun w => (Nat.zero_add _).symm) (fun w => (Nat.zero_add _).symm)
    (by omega_using [e4, hn]) (by omega_using [e4, hn]) (by rw [g0, e4]; omega_using [hX])
    (by rw [g6, e4]; omega_using [hAP]) (by rw [g0, e4, hk₃.rd, hk₃.wr, at0]; exact hnd)
    (by rw [g6, e4, hk₃.wr, at0]; exact hau) (by rw [g6, g0, e4, at0, at0]; exact hdis)) fun s₄ c₄ => ?_)
  rw [g6, g0, e4, at0, at0] at c₄
  refine wp_dp (eval_imm (encodable_n hz)) fun s₅ u₅ => wp_dp (eval_imm (by decide)) fun s₆ u₆ =>
    wp_cmp (eval_reg _ _) fun s₇ g₇ f₇ => WP.block_nil ?_
  have hg₄ : ∀ g, g ≠ .r12 → g ≠ .r2 → g ≠ .r1 → s₄.gpr g = t.gpr g := fun g a b c => by
    rw [c₄.gpr g a b, hg₃ g c]
  have h9' : s₆.gpr .r9 = BitVec.ofNat 32 (i + 1) := by
    rw [u₆.gpr]; simp only [dpAp]; rw [u₅.other _ (by decide), hg₄ _ (by decide) (by decide) (by decide), h9]
    exact ofNat_add32 _ _
  have hk : Keep t s₆ := hk₃.trans (c₄.keep.trans ((upd_keep u₅).trans (upd_keep u₆)))
  refine ⟨fun g hg => ?_, by rw [f₇.sp, hk.sp], by rw [f₇.rd, hk.rd], by rw [f₇.wr, hk.wr],
    by rw [g₇, h9'], ?_, ?_, fun j hj => ?_, ?_⟩
  · rw [g₇, u₆.other _ (nt' hg .r9), u₅.other _ (nt' hg .r0),
      hg₄ g (nt' hg .r12) (nt' hg .r2) (nt' hg .r1)]
  · rw [g₇, u₆.other _ (by decide), u₅.gpr]; simp only [dpAp]
    rw [hg₄ _ (by decide) (by decide) (by decide), h0]
  · rw [f₇.z, h9', u₆.other _ (by decide), u₅.other _ (by decide), hg₄ _ (by decide) (by decide) (by decide), h8]
    exact z_sub (by omega_using [hic, hc]) (by omega_using [hc])
  · rw [f₇.mem, u₆.mem, u₅.mem, c₄.bytes j (by omega_using [hj, e4]), hm₃, xor_ite]
    by_cases hc' : A + i = V
    · rw [decide_eq_true hc', ite_eq_left rfl, ite_eq_left hc']
    · rw [decide_eq_false hc', ite_eq_right (by decide), ite_eq_right hc']
  · rw [f₇.mem, u₆.mem, u₅.mem, ← hm₃]
    exact c₄.frame

/-! ## The scan of a height -/

/-- The bytes XORed into the path's node after `i` passes of the scan: byte
`j` of node `sib - first`, if it is among the first `i`. -/
def acc (m : Mem) (ND : Addr) (n first sib i j : Nat) : Byte :=
  if first ≤ sib ∧ sib < first + i then m (ND + BitVec.ofNat 64 ((sib - first) * n) + BitVec.ofNat 64 j) else 0

theorem acc_zero (m : Mem) (ND : Addr) (n first sib j : Nat) : acc m ND n first sib 0 j = 0 := by
  simp only [acc, Nat.add_zero]; exact ite_eq_right (fun h => absurd h.2 (by omega_using [h.1]))

theorem acc_succ (m : Mem) (ND : Addr) (n first sib i j : Nat) :
    (if first + i = sib then m (ND + BitVec.ofNat 64 (i * n) + BitVec.ofNat 64 j) else 0) ^^^ acc m ND n first sib i j =
      acc m ND n first sib (i + 1) j := by
  simp only [acc]
  by_cases h : first + i = sib
  · rw [ite_eq_left h, ite_eq_right (by omega_using [h]), ite_eq_left (by omega_using [h]),
      show sib - first = i by omega_using [h]]
    simp
  · rw [ite_eq_right h]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.zero_xor]
    by_cases h' : first ≤ sib ∧ sib < first + i
    · rw [ite_eq_left h', ite_eq_left (by omega_using [h'])]
    · rw [ite_eq_right h', ite_eq_right (by omega_using [h, h'])]

theorem ofNat_xor1 {I : Nat} (hI : I < 2 ^ 31) : BitVec.ofNat 32 I ^^^ 1 = BitVec.ofNat 32 (I ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega_using [hI]), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (n := 31)
      hI (by decide)) (by decide))]

/-- The scan of a height (`scanInit`, then the loop of `scanBody`): the `c`
nodes at `NB` (`scratch + oN`), the path's node at `AP` (`r6`), `⌊idx / 2^z⌋ = I` in
`r10` and `⌊capBase / 2^z⌋ = A` in `r5`. Byte `j` of the path's node is
XORed with byte `j` of the node whose index in its tree, `A + i`, is the
sibling `I ⊕ 1`, if one is. -/
theorem scan_ok {p : Params} (hz : NFam p) {NB AP : BitVec 32} {c I A : Nat} {t : State} {Q : State → Prop}
    (h4 : t.gpr .r4 + BitVec.ofNat 32 Layout.oN = NB) (h6 : t.gpr .r6 = AP) (h8 : t.gpr .r8 = BitVec.ofNat 32 c)
    (h10 : t.gpr .r10 = BitVec.ofNat 32 I) (h5 : t.gpr .r5 = BitVec.ofNat 32 A)
    (hc0 : 1 ≤ c) (hc : c ≤ 2 ^ 14) (hI : I < 2 ^ 31) (hA : A < 2 ^ 30)
    (hNB : NB.toNat + c * p.n ≤ 2 ^ 32) (hAP : AP.toNat + p.n ≤ 2 ^ 32)
    (hnd : ∀ i < c, InRegions (t.rd ++ t.wr) (State.addr NB + BitVec.ofNat 64 (i * p.n)) p.n)
    (hau : InRegions t.wr (State.addr AP) p.n)
    (hdis : ∀ i < c, Region.Disjoint ⟨State.addr AP, p.n⟩ ⟨State.addr NB + BitVec.ofNat 64 (i * p.n), p.n⟩)
    (k : ∀ t', (∀ g ∉ SR, g ≠ .r3 → t'.gpr g = t.gpr g) → t'.sp = t.sp → t'.rd = t.rd → t'.wr = t.wr →
      (∀ j < p.n, t'.mem (State.addr AP + BitVec.ofNat 64 j) =
        acc t.mem (State.addr NB) p.n A (I ^^^ 1) c j ^^^ t.mem (State.addr AP + BitVec.ofNat 64 j)) →
      Frame [⟨State.addr AP, p.n⟩] t.mem t'.mem → Q t') :
    WP isa (.seq (.block Tree.scanInit) (.loop (.block (Tree.scanBody ⟨p.n, p.len⟩)) .ne)) t Q := by
  have hn := hz.n32
  have hV : I ^^^ 1 < 2 ^ 31 := Nat.xor_lt_two_pow (n := 31) hI (by decide)
  have hX : ∀ i < c, (NB + BitVec.ofNat 32 (i * p.n)).toNat + p.n ≤ 2 ^ 32 ∧
      State.addr (NB + BitVec.ofNat 32 (i * p.n)) = State.addr NB + BitVec.ofNat 64 (i * p.n) := by
    intro i hi
    have hl : i * p.n + p.n ≤ c * p.n := by
      have := Nat.mul_le_mul_right p.n (show i + 1 ≤ c by omega_using [hi]); rwa [Nat.succ_mul] at this
    refine ⟨?_, addr_add (by omega_using [hl, hNB, hz.n16])⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i * p.n) (by omega_using [hl, hNB, hz.n16]),
      Nat.mod_eq_of_lt (by omega_using [hl, hNB, hz.n16])]
    omega_using [hl, hNB]
  simp only [Tree.scanInit, List.cons_append, List.nil_append]
  rw [← List.append_nil (lea .r0 .r4 Layout.oN)]
  refine WP.seq (wp_dp (eval_imm (by decide)) fun s₁ u₁ => wp_mov (eval_imm (by decide)) fun s₂ u₂ =>
    lea_ok (.inl (by decide)) fun s₃ u₃ => WP.block_nil ?_)
  let Inv : Nat → State → Prop := fun m s => ∃ i, m = c - i ∧ i < c ∧
    (∀ g ∉ SR, g ≠ .r3 → s.gpr g = t.gpr g) ∧ s.gpr .r3 = BitVec.ofNat 32 (I ^^^ 1) ∧
    s.gpr .r9 = BitVec.ofNat 32 i ∧ s.gpr .r0 = NB + BitVec.ofNat 32 (i * p.n) ∧
    s.sp = t.sp ∧ s.rd = t.rd ∧ s.wr = t.wr ∧
    (∀ j < p.n, s.mem (State.addr AP + BitVec.ofNat 64 j) =
      acc t.mem (State.addr NB) p.n A (I ^^^ 1) i j ^^^ t.mem (State.addr AP + BitVec.ofNat 64 j)) ∧
    Frame [⟨State.addr AP, p.n⟩] t.mem s.mem
  have hm₃ : s₃.mem = t.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  refine WP.loop (M := isa) Inv (fun m s hI' => ?_) c s₃ ⟨0, by omega_using [], hc0, fun g hg h3 => ?_, ?_, ?_, ?_,
    by rw [u₃.sp, u₂.sp, u₁.sp], by rw [u₃.rd, u₂.rd, u₁.rd], by rw [u₃.wr, u₂.wr, u₁.wr],
    fun j hj => by rw [acc_zero, hm₃]; simp, by rw [hm₃]; exact Frame.refl _ _⟩
  rotate_left
  · rw [u₃.other _ (nt' hg .r0), u₂.other _ (nt' hg .r9), u₁.other _ h3]
  · rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; simp only [dpAp]; rw [h10, ofNat_xor1 hI]
  · rw [u₃.other _ (by decide), u₂.gpr]; rfl
  · rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h4, Nat.zero_mul]; exact (BitVec.add_zero NB).symm
  obtain ⟨i, rfl, hic, hg, h3, h9, h0, hsp, hrd, hwr, hacc, hf⟩ := hI'
  obtain ⟨hXf, hXa⟩ := hX i hic
  have hnode : ∀ j < p.n, s.mem (State.addr NB + BitVec.ofNat 64 (i * p.n) + BitVec.ofNat 64 j) =
      t.mem (State.addr NB + BitVec.ofNat 64 (i * p.n) + BitVec.ofNat 64 j) :=
    fun j hj => hf.bytes (R := ⟨State.addr NB + BitVec.ofNat 64 (i * p.n), p.n⟩) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (hdis i hic).symm) (by show p.n ≤ 2 ^ 64; omega_using [hn]) hj
  refine WP.mono (scanBody_ok hz (X := NB + BitVec.ofNat 32 (i * p.n)) (AP := AP) (i := i) (c := c) (A := A)
    (V := I ^^^ 1) h0 (by rw [hg _ (by decide) (by decide), h6]) (by rw [hg _ (by decide) (by decide), h8]) h9
    (by rw [hg _ (by decide) (by decide), h5]) h3 hic hc hA hV hXf hAP
    (by rw [hrd, hwr, hXa]; exact hnd i hic) (by rw [hwr]; exact hau) (by rw [hXa]; exact hdis i hic))
    fun s' ⟨g', sp', rd', wr', x9', x0', z', by', f'⟩ => ?_
  rw [hXa] at by'
  have hI'' : ∀ j < p.n, s'.mem (State.addr AP + BitVec.ofNat 64 j) =
      acc t.mem (State.addr NB) p.n A (I ^^^ 1) (i + 1) j ^^^ t.mem (State.addr AP + BitVec.ofNat 64 j) := by
    intro j hj
    rw [by' j hj, hacc j hj, hnode j hj, ← BitVec.xor_assoc, acc_succ]
  have hf' : Frame [⟨State.addr AP, p.n⟩] t.mem s'.mem := hf.trans f'
  have hg' : ∀ g ∉ SR, g ≠ .r3 → s'.gpr g = t.gpr g := fun g h₁ h₂ => by rw [g' g h₁, hg g h₁ h₂]
  by_cases he : i + 1 = c
  · refine .inl ⟨by show some (!s'.z) = _; rw [z', decide_eq_true he]; rfl, k s' hg' (by rw [sp', hsp])
      (by rw [rd', hrd]) (by rw [wr', hwr]) ?_ hf'⟩
    rw [← he]; exact hI''
  · refine .inr ⟨by show some (!s'.z) = _; rw [z', decide_eq_false he]; rfl, c - (i + 1), by omega_using [hic, he],
      i + 1, rfl, by omega_using [hic, he], hg', by rw [g' _ (by decide), h3], x9', ?_, by rw [sp', hsp],
      by rw [rd', hrd], by rw [wr', hwr], hI'', hf'⟩
    rw [x0', BitVec.add_assoc, ofNat_add32, Nat.succ_mul]

theorem getD_xorB {a b : List Byte} {j : Nat} (ha : j < a.length) (hb : j < b.length) :
    (xorB a b).getD j 0 = a.getD j 0 ^^^ b.getD j 0 := by
  simp [xorB, List.getD_eq_getElem?_getD, List.getElem?_zipWith, ha, hb]

theorem length_pick {n : Nat} {L : List (List Byte)} (hL : ∀ i < L.length, (L.getD i []).length = n)
    (first idx z : Nat) : (pick n L first idx z).length = n := by
  simp only [pick]
  by_cases h : first ≤ idx / 2 ^ z ^^^ 1 ∧ idx / 2 ^ z ^^^ 1 < first + L.length
  · rw [ite_eq_left h]; exact hL _ (by omega_using [h])
  · rw [ite_eq_right h]; exact Proof.SlhDsa.length_toByte 0 n

/-- The scan's bytes are those of `pick`. -/
theorem scan_pick {m m' : Mem} {ND AP : Addr} {n first idx z c : Nat} {L : List (List Byte)}
    (hlen : L.length = c) (hL : ∀ i < c, bytesAt m (ND + BitVec.ofNat 64 (i * n)) n = L.getD i [])
    (h : ∀ j < n, m' (AP + BitVec.ofNat 64 j) =
      acc m ND n first (idx / 2 ^ z ^^^ 1) c j ^^^ m (AP + BitVec.ofNat 64 j)) :
    bytesAt m' AP n = xorB (bytesAt m AP n) (pick n L first idx z) := by
  have hl : ∀ i < L.length, (L.getD i []).length = n := fun i hi => by
    rw [← hL i (by omega_using [hi, hlen])]; simp [bytesAt]
  refine bytesAt_eq (by simp [xorB, bytesAt, length_pick hl]) fun j hj => ?_
  rw [h j hj, getD_xorB (by simp [bytesAt]; omega_using [hj]) (by rw [length_pick hl]; exact hj), getD_bytesAt _ _ hj,
    BitVec.xor_comm]
  congr 1
  simp only [pick, acc]
  by_cases hc : first ≤ idx / 2 ^ z ^^^ 1 ∧ idx / 2 ^ z ^^^ 1 < first + c
  · rw [ite_eq_left hc, ite_eq_left (by rw [hlen]; exact hc), ← hL _ (by omega_using [hc]), getD_bytesAt _ _ hj]
  · rw [ite_eq_right hc, ite_eq_right (by rw [hlen]; exact hc), Proof.SlhDsa.getD_toByte_zero]

end VG.Proof.SlhDsa.Arm.Levels
