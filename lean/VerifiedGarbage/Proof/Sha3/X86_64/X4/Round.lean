module

public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Wp
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Sha3.X86_64.Permute
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Sha3.Lanes
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# Keccak-f[1600] four times at once on x86-64: one round

One round (`round`) of the four interleaved states at `rdi` to those at `rsi`,
lane by lane (`Proof.Sha3.out`) in each of the four elements, and the swap of
`rdi` and `rsi` after it: from the column parities `C[x]` of its input in
`preg x` (`cols` computes the first round's, `columns_ok`) to those of its
output (`parN`, `C_outState`). The proof follows the scalar one
(`Proof/Sha3/X86_64/Permute.lean`).
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.X4

open VG VG.X86_64 VG.Impl.Sha3.X86_64.X4
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.Sha3 (C D B out rotl outState)
open VG.Impl.Sha3 (piSrc rhoOff)
open VG.Proof.Sha3.X86_64 (ea_at wp_mov wp_movm wp_store wp_addi wp_cmp wp_nil)

abbrev KState := Spec.Sha3.State
abbrev Lane := Spec.Sha3.Lane

/-! ## The four states in memory -/

/-- Lane `i` of state `k` of the four at `p`. -/
abbrev la (p : Addr) (i k : Nat) : Addr := p + BitVec.ofNat 64 (32 * i + 8 * k)

/-- The four states at `p` hold `A 0`, …, `A 3`. -/
def Lanes4 (m : Mem) (p : Addr) (A : Nat → KState) : Prop :=
  ∀ i < 25, ∀ k < 4, m.readW (la p i k) 64 = (A k)[i]!

theorem la_eq (p : Addr) (i k : Nat) :
    p + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * k) = la p i k := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Where a round reads and writes: the states at `src`, the round constant
at `rcp`, and the states at `dst`, which overlap neither. -/
structure Env (rd wr : List Region) (src dst rcp : Addr) : Prop where
  src_in : ∀ i < 25, InRegions (rd ++ wr) (src + BitVec.ofNat 64 (32 * i)) 32
  dst_out : ∀ i < 25, InRegions wr (dst + BitVec.ofNat 64 (32 * i)) 32
  rc_in : InRegions (rd ++ wr) rcp 32
  dst_src : Region.Disjoint ⟨dst, 800⟩ ⟨src, 800⟩
  dst_rc : Region.Disjoint ⟨dst, 800⟩ ⟨rcp, 32⟩

theorem la_contains (p : Addr) {i k : Nat} (hi : i < 25) (hk : k < 4) :
    (⟨p, 800⟩ : Region).Contains (la p i k) (64 / 8) :=
  Offset.contains_base p (by omega_arith) (by omega_arith)

theorem Env.src_frame {rd wr : List Region} {src dst rcp : Addr} (h : Env rd wr src dst rcp)
    {m m' : Mem} (hf : Frame [⟨dst, 800⟩] m m') {i k : Nat} (hi : i < 25) (hk : k < 4) :
    m'.readW (la src i k) 64 = m.readW (la src i k) 64 :=
  hf.readW (la_contains src hi hk) (by simpa using h.dst_src.symm) (by decide)

theorem Env.rc_frame {rd wr : List Region} {src dst rcp : Addr} (h : Env rd wr src dst rcp)
    {m m' : Mem} (hf : Frame [⟨dst, 800⟩] m m') {k : Nat} (hk : k < 4) :
    m'.readW (la rcp 0 k) 64 = m.readW (la rcp 0 k) 64 :=
  hf.readW (Offset.contains_base rcp (show 32 * 0 + 8 * k + 64 / 8 ≤ 32 by omega_arith) (by omega_arith))
    (by simpa using h.dst_rc.symm) (by decide)

/-! ## Registers -/

theorem creg_inj : ∀ x < 5, ∀ x' < 5, creg x = creg x' → x = x' := by decide
theorem dreg_inj : ∀ x < 5, ∀ x' < 5, dreg x = dreg x' → x = x' := by decide
theorem creg_dreg : ∀ x < 5, ∀ x' < 5, creg x ≠ dreg x' := by decide
theorem preg_inj : ∀ x < 5, ∀ x' < 5, preg x = preg x' → x = x' := by decide
theorem preg_creg : ∀ x < 5, ∀ x' < 5, preg x ≠ creg x' := by decide
theorem preg_dreg : ∀ x < 5, ∀ x' < 5, preg x ≠ dreg x' := by decide
theorem T_creg : ∀ x < 5, T ≠ creg x := by decide
theorem T_dreg : ∀ x < 5, T ≠ dreg x := by decide
theorem T_preg : ∀ x < 5, T ≠ preg x := by decide

theorem creg_ne {x x' : Nat} (hx : x < 5) (hx' : x' < 5) (h : x' ≠ x) : creg x' ≠ creg x :=
  fun e => h (creg_inj x' hx' x hx e)

theorem dreg_ne {x x' : Nat} (hx : x < 5) (hx' : x' < 5) (h : x' ≠ x) : dreg x' ≠ dreg x :=
  fun e => h (dreg_inj x' hx' x hx e)

theorem preg_ne {x x' : Nat} (hx : x < 5) (hx' : x' < 5) (h : x' ≠ x) : preg x' ≠ preg x :=
  fun e => h (preg_inj x' hx' x hx e)

/-! ## Vector code -/

/-- `s'` differs from `s` only in the vector registers `ws` (and the flags). -/
structure VW (s s' : State) (ws : List XReg) : Prop where
  other : ∀ r, r ∉ ws → ∀ k < 4, q4 s' r k = q4 s r k
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr

theorem VW.refl (s : State) (ws : List XReg) : VW s s ws := ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem VW.trans {s₁ s₂ s₃ : State} {ws : List XReg} (h₁ : VW s₁ s₂ ws) (h₂ : VW s₂ s₃ ws) : VW s₁ s₃ ws :=
  ⟨fun r h k hk => (h₂.other r h k hk).trans (h₁.other r h k hk), h₂.gpr.trans h₁.gpr,
    h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr⟩

theorem VUpd.vw {s s' : State} {d : XReg} {v : Nat → BitVec 64} (h : VUpd s s' d v) {ws : List XReg}
    (hd : d ∈ ws) : VW s s' ws :=
  ⟨fun r hr k hk => h.other r (fun e => hr (e ▸ hd)) k hk, h.gpr, h.mem, h.rd, h.wr⟩

theorem VW.upd {s₀ s s' : State} {ws : List XReg} (h : VW s₀ s ws) {d : XReg} {v : Nat → BitVec 64}
    (u : VUpd s s' d v) (hd : d ∈ ws) : VW s₀ s' ws := h.trans (u.vw hd)

/-- A load of lane `i` of the four states at `p` (`= b`), as they were at `s₀`. -/
theorem wp_ld {is : List Instr} {Q : State → Prop} {s₀ s : State} {ws : List XReg} (h : VW s₀ s ws)
    {b : Reg} {p : Addr} {i : Nat} {d : XReg} (hb : s₀.gpr b = p)
    (hin : InRegions (s₀.rd ++ s₀.wr) (p + BitVec.ofNat 64 (32 * i)) 32)
    (k : ∀ s', VUpd s s' d (fun k => s₀.mem.readW (la p i k) 64) → WP isa (.block is) s' Q) :
    WP isa (.block (ld d b i :: is)) s Q :=
  wp_vld (by rw [ea_at, h.gpr, hb]) (by rw [h.rd, h.wr]; exact hin) fun s' u =>
    k s' ⟨fun j hj => by rw [u.val j hj, h.mem, la_eq], u.other, u.gpr, u.mem, u.rd, u.wr⟩

/-! ## θ -/

/-- What the round reads before it writes: the states at `src`. -/
structure Src (s : State) (src : Addr) (A : Nat → KState) : Prop where
  rdi : s.gpr .rdi = src
  src_in : ∀ i < 25, InRegions (s.rd ++ s.wr) (src + BitVec.ofNat 64 (32 * i)) 32
  lanes : Lanes4 s.mem src A

/-- `vpxor d, d, [b + 32 i]`, lane `i` of the four states at `p` (`= b`), as they were at `s₀`. -/
theorem wp_xld {is : List Instr} {Q : State → Prop} {s₀ s : State} {ws : List XReg} (h : VW s₀ s ws)
    {b : Reg} {p : Addr} {i : Nat} {d : XReg} (hb : s₀.gpr b = p)
    (hin : InRegions (s₀.rd ++ s₀.wr) (p + BitVec.ofNat 64 (32 * i)) 32)
    (k : ∀ s', VUpd s s' d (fun k => q4 s d k ^^^ s₀.mem.readW (la p i k) 64) → WP isa (.block is) s' Q) :
    WP isa (.block (vbl .vpxor d d b i :: is)) s Q :=
  wp_vxorLd (by rw [ea_at, h.gpr, hb]) (by rw [h.rd, h.wr]; exact hin) fun s' u =>
    k s' ⟨fun j hj => by rw [u.val j hj, h.mem, la_eq], u.other, u.gpr, u.mem, u.rd, u.wr⟩

theorem column_ok (x : Nat) (hx : x < 5) (s : State) (src : Addr) (A : Nat → KState) (hs : Src s src A) :
    WP isa (.block (column x)) s fun s' =>
      VW s s' [preg x] ∧ ∀ k < 4, q4 s' (preg x) k = C (A k) x := by
  have m₁ : preg x ∈ [preg x] := by simp
  have w₀ := VW.refl s [preg x]
  unfold column
  refine wp_ld w₀ hs.rdi (hs.src_in _ (by omega_arith)) fun s₁ u₁ => ?_
  have w₁ := w₀.upd u₁ m₁
  refine wp_xld w₁ hs.rdi (hs.src_in _ (by omega_arith)) fun s₂ u₂ => ?_
  have w₂ := w₁.upd u₂ m₁
  refine wp_xld w₂ hs.rdi (hs.src_in _ (by omega_arith)) fun s₃ u₃ => ?_
  have w₃ := w₂.upd u₃ m₁
  refine wp_xld w₃ hs.rdi (hs.src_in _ (by omega_arith)) fun s₄ u₄ => ?_
  have w₄ := w₃.upd u₄ m₁
  refine wp_xld w₄ hs.rdi (hs.src_in _ (by omega_arith)) fun s₅ u₅ => wp_nil ⟨w₄.upd u₅ m₁, fun k hk => ?_⟩
  simp only [u₅.val k hk, u₄.val k hk, u₃.val k hk, u₂.val k hk, u₁.val k hk, hs.lanes x (by omega_arith) k hk,
    hs.lanes (x + 5) (by omega_arith) k hk, hs.lanes (x + 10) (by omega_arith) k hk, hs.lanes (x + 15) (by omega_arith) k hk,
    hs.lanes (x + 20) (by omega_arith) k hk]
  rfl

/-- `s'` agrees with `s` but for the vector registers and the flags. -/
structure Same (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr

theorem Same.refl (s : State) : Same s s := ⟨rfl, rfl, rfl, rfl⟩

theorem Same.trans {s₁ s₂ s₃ : State} (h₁ : Same s₁ s₂) (h₂ : Same s₂ s₃) : Same s₁ s₃ :=
  ⟨h₂.gpr.trans h₁.gpr, h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr⟩

theorem VW.same {s s' : State} {ws : List XReg} (h : VW s s' ws) : Same s s' := ⟨h.gpr, h.mem, h.rd, h.wr⟩

theorem Src.same {s s' : State} {src : Addr} {A : Nat → KState} (h : Src s src A) (hw : Same s s') :
    Src s' src A :=
  ⟨by rw [hw.gpr, h.rdi], by rw [hw.rd, hw.wr]; exact h.src_in, by rw [hw.mem]; exact h.lanes⟩

/-- After the first `n` columns. -/
def ColInv (s₀ : State) (A : Nat → KState) (n : Nat) (s : State) : Prop :=
  Same s₀ s ∧ ∀ x < n, ∀ k < 4, q4 s (preg x) k = C (A k) x

theorem columns_ok (s₀ : State) (src : Addr) (A : Nat → KState) (hs : Src s₀ src A) :
    WP isa (.block cols) s₀ (ColInv s₀ A 5) := by
  refine wp_range_flatMap (M := isa) (ColInv s₀ A) (fun x s hx ⟨hw, hc⟩ => ?_) 5 (Nat.le_refl _) s₀
    ⟨Same.refl _, fun _ h => absurd h (by omega_arith)⟩
  refine WP.mono (column_ok x hx s src A (hs.same hw)) fun s' ⟨h, hv⟩ => ⟨hw.trans h.same, fun x' hx' k hk => ?_⟩
  by_cases e : x' = x
  · subst e; exact hv k hk
  · rw [h.other _ (by simpa using preg_ne hx (by omega_arith) e) k hk, hc x' (by omega_arith) k hk]

/-! ## D -/

theorem rotr63 (v : BitVec 64) : v <<< 1 ||| v >>> 63 = v.rotateRight 63 := by
  have := shr_or_shl v (n := 1) (by decide) (by decide)
  rwa [BitVec.or_comm] at this

theorem dcol_ok (x : Nat) (_hx : x < 5) (s : State) (A : Nat → KState)
    (hc : ∀ x' < 5, ∀ k < 4, q4 s (preg x') k = C (A k) x') :
    WP isa (.block (dcol x)) s fun s' =>
      VW s s' [T, dreg x] ∧ ∀ k < 4, q4 s' (dreg x) k = D (A k) x := by
  have h1 : (x + 1) % 5 < 5 := Nat.mod_lt _ (by omega_arith)
  have h4 : (x + 4) % 5 < 5 := Nat.mod_lt _ (by omega_arith)
  have w₀ := VW.refl s [T, dreg x]
  unfold dcol
  refine wp_vshl (by decide) fun s₁ u₁ => wp_vshr (by decide) fun s₂ u₂ => wp_vor fun s₃ u₃ =>
    wp_vxor fun s₄ u₄ => wp_nil ⟨(((w₀.upd u₁ (by simp)).upd u₂ (by simp)).upd u₃ (by simp)).upd u₄ (by simp),
      fun k hk => ?_⟩
  simp only [u₄.val k hk, u₃.val k hk, u₃.other _ (preg_dreg _ h4 x _hx) k hk, u₂.val k hk,
    u₂.other _ (T_dreg x _hx) k hk, u₂.other _ (preg_dreg _ h4 x _hx) k hk, u₁.val k hk,
    u₁.other _ (T_preg _ h1).symm k hk, u₁.other _ (T_preg _ h4).symm k hk, hc _ h1 k hk, hc _ h4 k hk,
    BitVec.or_comm (C (A k) ((x + 1) % 5) >>> 63), rotr63]
  rfl

/-- After the first `n` of the `D[x]`. -/
def DInv (s₀ : State) (A : Nat → KState) (n : Nat) (s : State) : Prop :=
  Same s₀ s ∧ (∀ x < 5, ∀ k < 4, q4 s (preg x) k = C (A k) x) ∧ ∀ x < n, ∀ k < 4, q4 s (dreg x) k = D (A k) x

theorem dcols_ok (s₀ : State) (A : Nat → KState) (hc : ∀ x < 5, ∀ k < 4, q4 s₀ (preg x) k = C (A k) x) :
    WP isa (.block ((List.range 5).flatMap dcol)) s₀ (DInv s₀ A 5) := by
  refine wp_range_flatMap (M := isa) (DInv s₀ A) (fun x s hx ⟨hw, hcs, hd⟩ => ?_) 5 (Nat.le_refl _) s₀
    ⟨Same.refl _, hc, fun _ h => absurd h (by omega_arith)⟩
  refine WP.mono (dcol_ok x hx s A hcs) fun s' ⟨h, hv⟩ => ⟨hw.trans h.same, fun x' hx' k hk => ?_, fun x' hx' k hk => ?_⟩
  · rw [h.other _ (by simpa using ⟨(T_preg x' hx').symm, preg_dreg x' hx' x hx⟩) k hk, hcs x' hx' k hk]
  · by_cases e : x' = x
    · subst e; exact hv k hk
    · rw [h.other _ (by simpa using ⟨(T_dreg x' (by omega_arith)).symm, dreg_ne hx (by omega_arith) e⟩) k hk,
        hd x' (by omega_arith) k hk]

/-! ## A plane -/

theorem laneB_ok (x y : Nat) (hx : x < 5) (_hy : y < 5) (s : State) (src : Addr) (A : Nat → KState)
    (hs : Src s src A) (hd : ∀ x' < 5, ∀ k < 4, q4 s (dreg x') k = D (A k) x') :
    WP isa (.block (laneB x y)) s fun s' =>
      VW s s' [creg x, T] ∧ ∀ k < 4, q4 s' (creg x) k = B (A k) x y := by
  have hj : piSrc x y < 25 := by simp only [piSrc]; omega_arith
  have hk5 : (x + 3 * y) % 5 < 5 := Nat.mod_lt _ (by omega_arith)
  have cT : creg x ≠ T := (T_creg x hx).symm
  have w₀ := VW.refl s [creg x, T]
  unfold laneB
  rw [List.cons_append, List.cons_append]
  refine wp_ld w₀ hs.rdi (hs.src_in _ hj) fun s₁ u₁ => wp_vxor fun s₂ u₂ => ?_
  have w₂ := (w₀.upd u₁ (by simp)).upd u₂ (by simp)
  have hv : ∀ k < 4, q4 s₂ (creg x) k = (A k)[piSrc x y]! ^^^ D (A k) ((x + 3 * y) % 5) := fun k hk => by
    simp only [u₂.val k hk, u₁.val k hk, u₁.other _ (creg_dreg x hx _ hk5).symm k hk, hd _ hk5 k hk,
      hs.lanes _ hj k hk]
  split
  · rename_i h0
    refine wp_nil ⟨w₂, fun k hk => ?_⟩
    rw [hv k hk, B, rotl, h0, ite_eq_left rfl]
  · rename_i h0
    have hr := Proof.Sha3.rhoOff_lt _ hj
    refine wp_vshl hr fun s₃ u₃ => wp_vshr (by omega_arith) fun s₄ u₄ => wp_vor fun s₅ u₅ =>
      wp_nil ⟨((w₂.upd u₃ (by simp)).upd u₄ (by simp)).upd u₅ (by simp), fun k hk => ?_⟩
    simp only [u₅.val k hk, u₄.val k hk, u₄.other _ cT.symm k hk, u₃.val k hk, u₃.other _ cT k hk, hv k hk]
    rw [shr_or_shl _ (by omega_arith) hr, B, rotl, ite_eq_right h0]

/-- After the first `n` lanes `B[x]` of plane `y`. -/
def BInv (s₀ : State) (A : Nat → KState) (y n : Nat) (s : State) : Prop :=
  Same s₀ s ∧ (∀ x < 5, ∀ k < 4, q4 s (dreg x) k = D (A k) x) ∧
    (∀ x < 5, ∀ k < 4, q4 s (preg x) k = q4 s₀ (preg x) k) ∧ ∀ x < n, ∀ k < 4, q4 s (creg x) k = B (A k) x y

theorem laneBs_ok (y : Nat) (hy : y < 5) (s₀ : State) (src : Addr) (A : Nat → KState) (hs : Src s₀ src A)
    (hd : ∀ x < 5, ∀ k < 4, q4 s₀ (dreg x) k = D (A k) x) :
    WP isa (.block ((List.range 5).flatMap fun x => laneB x y)) s₀ (BInv s₀ A y 5) := by
  refine wp_range_flatMap (M := isa) (BInv s₀ A y) (fun x s hx ⟨hw, hds, hps, hb⟩ => ?_) 5 (Nat.le_refl _) s₀
    ⟨Same.refl _, hd, fun _ _ _ _ => rfl, fun _ h => absurd h (by omega_arith)⟩
  refine WP.mono (laneB_ok x y hx hy s src A (hs.same hw) hds) fun s' ⟨h, hv⟩ =>
    ⟨hw.trans h.same, fun x' hx' k hk => ?_, fun x' hx' k hk => ?_, fun x' hx' k hk => ?_⟩
  · rw [h.other _ (by simpa using ⟨(creg_dreg x hx x' hx').symm, (T_dreg x' hx').symm⟩) k hk, hds x' hx' k hk]
  · rw [h.other _ (by simpa using ⟨preg_creg x' hx' x hx, (T_preg x' hx').symm⟩) k hk, hps x' hx' k hk]
  · by_cases e : x' = x
    · subst e; exact hv k hk
    · rw [h.other _ (by simpa using ⟨creg_ne hx (by omega_arith) e, (T_creg x' (by omega_arith)).symm⟩) k hk,
        hb x' (by omega_arith) k hk]

theorem not_eq_xor (v : Lane) : ~~~v = v ^^^ 0xffffffffffffffff := by
  rw [BitVec.xor_comm]; rfl

/-- The 64-bit element `k` of a 256-bit write, read back. -/
theorem readW_write256 (m : Mem) (a : Addr) (v : BitVec 256) {k : Nat} (hk : k < 4) :
    (m.writeW a v).readW (a + BitVec.ofNat 64 (8 * k)) 64 = v.extractLsb' (64 * k) 64 := by
  have e := readW_writeW_inside m a v (k := 8 * k) (n := 8) (by omega_arith) (by decide)
  rw [show 8 * (8 * k) = 64 * k by omega_arith] at e
  exact e

/-- The column parity of the first `n` planes of the output. -/
def parN (A : KState) (rc : Lane) (x : Nat) : Nat → Lane
  | 0 => 0
  | n + 1 => parN A rc x n ^^^ out A rc x n

theorem parN_one (A : KState) (rc : Lane) (x : Nat) : parN A rc x 1 = out A rc x 0 := by
  simp [parN]

/-- The column parities of the output, those `C[x]` of the next round. -/
theorem C_outState (A : KState) (rc : Lane) {x : Nat} (hx : x < 5) : C (outState A rc) x = parN A rc x 5 := by
  have e : ∀ y < 5, (outState A rc)[x + 5 * y]! = out A rc x y := fun y hy => by
    simp only [outState, show x + 5 * y < 25 by omega_arith, getElem!_pos, Vector.getElem_ofFn,
      show (x + 5 * y) % 5 = x by omega_arith, show (x + 5 * y) / 5 = y by omega_arith]
  have e0 : (outState A rc)[x]! = out A rc x 0 := by simpa using e 0 (by decide)
  have e1 : (outState A rc)[x + 5]! = out A rc x 1 := by simpa using e 1 (by decide)
  have e2 : (outState A rc)[x + 10]! = out A rc x 2 := by simpa using e 2 (by decide)
  have e3 : (outState A rc)[x + 15]! = out A rc x 3 := by simpa using e 3 (by decide)
  have e4 : (outState A rc)[x + 20]! = out A rc x 4 := by simpa using e 4 (by decide)
  simp [C, parN, e0, e1, e2, e3, e4]

/-- The store of lane `x + 5 y` of the output from `r`. -/
theorem st_ok {is : List Instr} {Q : State → Prop} {s : State} {dst : Addr} {x y : Nat} {r : XReg}
    (hrsi : s.gpr .rsi = dst) (hout : InRegions s.wr (dst + BitVec.ofNat 64 (32 * (x + 5 * y))) 32)
    (k : ∀ s', s'.gpr = s.gpr → (∀ x j, q4 s' x j = q4 s x j) →
      s'.mem = s.mem.writeW (dst + BitVec.ofNat 64 (32 * (x + 5 * y))) (s.ymm r) →
      s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.Sha3.X86_64.X4.st .rsi (x + 5 * y) r :: is)) s Q :=
  wp_vst (by rw [ea_at, hrsi]) hout k

theorem chi_ok (x y : Nat) (hx : x < 5) (hy : y < 5) (s : State) (dst rcp : Addr) (A : Nat → KState)
    (rc : Lane) (hrsi : s.gpr .rsi = dst) (hrdx : s.gpr .rdx = rcp)
    (hout : InRegions s.wr (dst + BitVec.ofNat 64 (32 * (x + 5 * y))) 32)
    (hrc_in : InRegions (s.rd ++ s.wr) (rcp + BitVec.ofNat 64 (32 * 0)) 32)
    (hrc : ∀ k < 4, s.mem.readW (la rcp 0 k) 64 = rc)
    (hb : ∀ x' < 5, ∀ k < 4, q4 s (creg x') k = B (A k) x' y)
    (hp : 0 < y → ∀ k < 4, q4 s (preg x) k = parN (A k) rc x y) :
    WP isa (.block (chi x y)) s fun s' =>
      s'.gpr = s.gpr ∧ (∀ r, r ≠ T → r ≠ preg x → ∀ k < 4, q4 s' r k = q4 s r k) ∧ s'.rd = s.rd ∧
      s'.wr = s.wr ∧ (∀ k < 4, q4 s' (preg x) k = parN (A k) rc x (y + 1)) ∧
      ∃ v : BitVec 256, s'.mem = s.mem.writeW (dst + BitVec.ofNat 64 (32 * (x + 5 * y))) v ∧
        ∀ k < 4, v.extractLsb' (64 * k) 64 = out (A k) rc x y := by
  have h1 : (x + 1) % 5 < 5 := Nat.mod_lt _ (by omega_arith)
  have h2 : (x + 2) % 5 < 5 := Nat.mod_lt _ (by omega_arith)
  have bP : ∀ x' < 5, creg x' ≠ preg x := fun x' hx' => (preg_creg x hx x' hx').symm
  unfold chi
  by_cases y0 : y = 0
  · subst y0
    simp only [ite_true, List.cons_append]
    have w₀ := VW.refl s [preg x]
    refine wp_vandn fun s₁ u₁ => wp_vxor fun s₂ u₂ => ?_
    have w₂ := (w₀.upd u₁ (by simp)).upd u₂ (by simp)
    have ht : ∀ k < 4, q4 s₂ (preg x) k = (B (A k) ((x + 1) % 5) 0 ^^^ 0xffffffffffffffff) &&&
        B (A k) ((x + 2) % 5) 0 ^^^ B (A k) x 0 := fun k hk => by
      simp only [u₂.val k hk, u₁.val k hk, u₁.other _ (bP x hx) k hk, hb _ h1 k hk, hb _ h2 k hk,
        hb _ hx k hk, not_eq_xor]
    -- The store, from a state that differs from `s` only in `preg x`.
    have fin : ∀ s₅ : State, VW s s₅ [preg x] → (∀ k < 4, q4 s₅ (preg x) k = out (A k) rc x 0) →
        WP isa (.block [Impl.Sha3.X86_64.X4.st .rsi x (preg x)]) s₅ fun s' =>
          s'.gpr = s.gpr ∧ (∀ r, r ≠ T → r ≠ preg x → ∀ k < 4, q4 s' r k = q4 s r k) ∧ s'.rd = s.rd ∧
          s'.wr = s.wr ∧ (∀ k < 4, q4 s' (preg x) k = parN (A k) rc x (0 + 1)) ∧
          ∃ v : BitVec 256, s'.mem = s.mem.writeW (dst + BitVec.ofNat 64 (32 * (x + 5 * 0))) v ∧
            ∀ k < 4, v.extractLsb' (64 * k) 64 = out (A k) rc x 0 := fun s₅ h₅ hv => by
      refine st_ok (x := x) (y := 0) (by rw [h₅.gpr, hrsi]) (by rw [h₅.wr]; exact hout)
        fun s₆ g₆ q₆ m₆ r₆ w₆ => wp_nil ?_
      refine ⟨by rw [g₆, h₅.gpr], fun r h₁ h₂ k hk => by rw [q₆, h₅.other r (by simp [h₂]) k hk],
        by rw [r₆, h₅.rd], by rw [w₆, h₅.wr], fun k hk => by rw [q₆, hv k hk, Nat.zero_add, parN_one],
        s₅.ymm (preg x), by rw [m₆, h₅.mem], fun k hk => ?_⟩
      rw [q4_ymm _ _ hk, hv k hk]
    by_cases h0 : x = 0
    · subst h0
      simp only [ite_true, List.cons_append, List.nil_append]
      refine wp_xld w₂ hrdx hrc_in fun s₃ u₃ => ?_
      refine fin s₃ (w₂.upd u₃ (by simp)) fun k hk => ?_
      simp only [u₃.val k hk, ht k hk, hrc k hk, out, and_self, ite_true]
    · simp only [h0, ite_false, List.nil_append]
      refine fin s₂ w₂ fun k hk => ?_
      rw [ht k hk, out]
      simp only [h0, false_and, ite_false]
  · simp only [y0, ite_false]
    have w₀ := VW.refl s [T, preg x]
    refine wp_vandn fun s₁ u₁ => wp_vxor fun s₂ u₂ => ?_
    have w₂ := (w₀.upd u₁ (by simp)).upd u₂ (by simp)
    have ht : ∀ k < 4, q4 s₂ T k = out (A k) rc x y := fun k hk => by
      simp only [u₂.val k hk, u₁.val k hk, u₁.other _ (T_creg _ hx).symm k hk, hb _ h1 k hk, hb _ h2 k hk,
        hb _ hx k hk, not_eq_xor, out, y0, and_false, ite_false]
    refine st_ok (by rw [w₂.gpr, hrsi]) (by rw [w₂.wr]; exact hout) fun s₃ g₃ q₃ m₃ r₃ w₃ => ?_
    refine wp_vxor fun s₄ u₄ => wp_nil ?_
    have hpx : ∀ k < 4, q4 s₂ (preg x) k = parN (A k) rc x y := fun k hk => by
      rw [u₂.other _ (T_preg x hx).symm k hk, u₁.other _ (T_preg x hx).symm k hk]
      exact hp (by omega_arith) k hk
    refine ⟨by rw [u₄.gpr, g₃, w₂.gpr], fun r h₁ h₂ k hk => ?_, by rw [u₄.rd, r₃, w₂.rd],
      by rw [u₄.wr, w₃, w₂.wr], fun k hk => ?_, s₂.ymm T, by rw [u₄.mem, m₃, w₂.mem], fun k hk => ?_⟩
    · rw [u₄.other r h₂ k hk, q₃, w₂.other r (by simp [h₁, h₂]) k hk]
    · rw [u₄.val k hk, q₃, q₃, hpx k hk, ht k hk]; rfl
    · rw [q4_ymm _ _ hk, ht k hk]

/-- After `n` lanes of plane `y` of the output. -/
structure ChiInv (s₀ : State) (A : Nat → KState) (rc : Lane) (dst : Addr) (y n : Nat) (s : State) : Prop where
  gpr : s.gpr = s₀.gpr
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [⟨dst, 800⟩] s₀.mem s.mem
  dregs : ∀ x < 5, ∀ k < 4, q4 s (dreg x) k = D (A k) x
  bregs : ∀ x < 5, ∀ k < 4, q4 s (creg x) k = B (A k) x y
  pdone : ∀ x < n, ∀ k < 4, q4 s (preg x) k = parN (A k) rc x (y + 1)
  ptodo : 0 < y → ∀ x < 5, n ≤ x → ∀ k < 4, q4 s (preg x) k = parN (A k) rc x y
  lanes : ∀ j < 5 * y + n, ∀ k < 4, s.mem.readW (la dst j k) 64 = out (A k) rc (j % 5) (j / 5)

theorem chis_ok (y : Nat) (hy : y < 5) (s₀ : State) (src dst rcp : Addr) (A : Nat → KState) (rc : Lane)
    (he : Env s₀.rd s₀.wr src dst rcp) (hrsi : s₀.gpr .rsi = dst) (hrdx : s₀.gpr .rdx = rcp)
    (hrc : ∀ k < 4, s₀.mem.readW (la rcp 0 k) 64 = rc) (s : State) (hs : ChiInv s₀ A rc dst y 0 s) :
    WP isa (.block ((List.range 5).flatMap fun x => chi x y)) s (ChiInv s₀ A rc dst y 5) := by
  refine wp_range_flatMap (M := isa) (ChiInv s₀ A rc dst y) (fun x s hx hi => ?_) 5 (Nat.le_refl _) s hs
  have hj : x + 5 * y < 25 := by omega_arith
  refine WP.mono (chi_ok x y hx hy s dst rcp A rc (by rw [hi.gpr, hrsi]) (by rw [hi.gpr, hrdx])
    (by rw [hi.wr]; exact he.dst_out _ hj) (by rw [hi.rd, hi.wr]; simpa using he.rc_in)
    (fun k hk => by rw [he.rc_frame hi.frame hk, hrc k hk]) hi.bregs
    (fun hy0 k hk => hi.ptodo hy0 x hx (Nat.le_refl _) k hk))
    fun s' ⟨hg, hq, hrd, hwr, hpv, v, hm, hv⟩ => ?_
  refine ⟨hg.trans hi.gpr, hrd.trans hi.rd, hwr.trans hi.wr, ?_,
    fun x' hx' k hk => by rw [hq _ (T_dreg x' hx').symm (preg_dreg x hx x' hx').symm k hk, hi.dregs x' hx' k hk],
    fun x' hx' k hk => by rw [hq _ (T_creg x' hx').symm (preg_creg x hx x' hx').symm k hk, hi.bregs x' hx' k hk],
    fun x' hx' k hk => ?_, fun hy0 x' hx' hn k hk => ?_, fun j hj' k hk => ?_⟩
  · rw [hm]; exact hi.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base dst (by omega_arith) (by omega_arith))
  · by_cases e : x' = x
    · subst e; exact hpv k hk
    · rw [hq _ (T_preg x' (by omega_arith)).symm (preg_ne hx (by omega_arith) e) k hk, hi.pdone x' (by omega_arith) k hk]
  · rw [hq _ (T_preg x' hx').symm (preg_ne hx hx' (by omega_arith)) k hk, hi.ptodo hy0 x' hx' (by omega_arith) k hk]
  · rw [hm]
    by_cases e : j = x + 5 * y
    · subst e
      rw [← la_eq, readW_write256 _ _ _ hk, hv k hk, show (x + 5 * y) % 5 = x by omega_arith,
        show (x + 5 * y) / 5 = y by omega_arith]
    · have := readW_writeW_off s.mem dst v (d := 32 * j + 8 * k) (e := 32 * (x + 5 * y)) (n := 8)
        (by omega_arith) (by omega_arith) (by omega_arith)
      rw [this]
      exact hi.lanes j (by omega_arith) k hk

/-- After the first `y` planes of the output. -/
structure PInv (s₀ : State) (A : Nat → KState) (rc : Lane) (dst : Addr) (y : Nat) (s : State) : Prop where
  gpr : s.gpr = s₀.gpr
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [⟨dst, 800⟩] s₀.mem s.mem
  dregs : ∀ x < 5, ∀ k < 4, q4 s (dreg x) k = D (A k) x
  pregs : 0 < y → ∀ x < 5, ∀ k < 4, q4 s (preg x) k = parN (A k) rc x y
  lanes : ∀ j < 5 * y, ∀ k < 4, s.mem.readW (la dst j k) 64 = out (A k) rc (j % 5) (j / 5)

theorem planes_ok (s₀ : State) (src dst rcp : Addr) (A : Nat → KState) (rc : Lane)
    (he : Env s₀.rd s₀.wr src dst rcp) (hrdi : s₀.gpr .rdi = src) (hrsi : s₀.gpr .rsi = dst)
    (hrdx : s₀.gpr .rdx = rcp) (hA : Lanes4 s₀.mem src A) (hrc : ∀ k < 4, s₀.mem.readW (la rcp 0 k) 64 = rc)
    (hd : ∀ x < 5, ∀ k < 4, q4 s₀ (dreg x) k = D (A k) x) :
    WP isa (.block ((List.range 5).flatMap plane)) s₀ (PInv s₀ A rc dst 5) := by
  refine wp_range_flatMap (M := isa) (PInv s₀ A rc dst) (fun y s hy hi => ?_) 5 (Nat.le_refl _) s₀
    ⟨rfl, rfl, rfl, Frame.refl _ _, hd, fun h => absurd h (by omega_arith), fun _ h => absurd h (by omega_arith)⟩
  unfold plane
  rw [WP.block_append_iff]
  have hs : Src s src A := ⟨by rw [hi.gpr, hrdi], by rw [hi.rd, hi.wr]; exact he.src_in,
    fun i hi' k hk => by rw [he.src_frame hi.frame hi' hk, hA i hi' k hk]⟩
  refine WP.mono (laneBs_ok y hy s src A hs hi.dregs) fun s₁ ⟨hw, hds, hps, hb⟩ => ?_
  refine WP.mono (chis_ok y hy s₀ src dst rcp A rc he hrsi hrdx hrc s₁
    ⟨hw.gpr.trans hi.gpr, hw.rd.trans hi.rd, hw.wr.trans hi.wr, by rw [hw.mem]; exact hi.frame, hds, hb,
      fun _ h => absurd h (by omega_arith), fun hy0 x hx _ k hk => by rw [hps x hx k hk]; exact hi.pregs hy0 x hx k hk,
      fun j hj k hk => by rw [hw.mem]; exact hi.lanes j (by omega_arith) k hk⟩)
    fun s₂ h₂ => ⟨h₂.gpr, h₂.rd, h₂.wr, h₂.frame, h₂.dregs, fun _ x hx k hk => h₂.pdone x hx k hk,
      fun j hj => h₂.lanes j (by omega_arith)⟩

/-! ## The round -/

theorem tail_ok (s : State) :
    WP isa (.block [.mov .rax (.reg .rdi), .mov .rdi (.reg .rsi), .mov .rsi (.reg .rax),
      .alu .add .rdx (.imm 32), .alu .cmp .rdx (.reg .rcx)]) s fun s' =>
      s'.gpr .rdi = s.gpr .rsi ∧ s'.gpr .rsi = s.gpr .rdi ∧ s'.gpr .rdx = s.gpr .rdx + 32 ∧
      (∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.zf = some (s.gpr .rdx + 32 - s.gpr .rcx == 0) := by
  refine wp_mov fun s₁ h₁ => wp_mov fun s₂ h₂ => wp_mov fun s₃ h₃ => wp_addi fun s₄ h₄ =>
    wp_cmp fun s₅ g₅ m₅ r₅ w₅ _ z₅ => wp_nil ?_
  have e32 : BitVec.signExtend 64 (32 : BitVec 32) = (32 : BitVec 64) := by decide
  have dx : s₄.gpr .rdx = s.gpr .rdx + 32 := by
    rw [h₄.gpr, h₃.other _ (by decide), h₂.other _ (by decide), h₁.other _ (by decide), e32]
  have cx : s₄.gpr .rcx = s.gpr .rcx := by
    rw [h₄.other _ (by decide), h₃.other _ (by decide), h₂.other _ (by decide), h₁.other _ (by decide)]
  exact ⟨by rw [g₅, h₄.other _ (by decide), h₃.other _ (by decide), h₂.gpr, h₁.other _ (by decide)],
    by rw [g₅, h₄.other _ (by decide), h₃.gpr, h₂.other _ (by decide), h₁.gpr], by rw [g₅, dx],
    fun r ra rdi rsi rdx => by rw [g₅, h₄.other r rdx, h₃.other r rsi, h₂.other r rdi, h₁.other r ra],
    by rw [m₅, h₄.mem, h₃.mem, h₂.mem, h₁.mem], by rw [r₅, h₄.rd, h₃.rd, h₂.rd, h₁.rd],
    by rw [w₅, h₄.wr, h₃.wr, h₂.wr, h₁.wr], by rw [z₅, dx, cx]⟩

/-- The tail keeps the vector registers. -/
theorem tail_q4 (s : State) :
    WP isa (.block [.mov .rax (.reg .rdi), .mov .rdi (.reg .rsi), .mov .rsi (.reg .rax),
      .alu .add .rdx (.imm 32), .alu .cmp .rdx (.reg .rcx)]) s fun s' => ∀ r k, q4 s' r k = q4 s r k :=
  WP.cons rfl (WP.cons rfl (WP.cons rfl (WP.cons rfl (WP.cons rfl (wp_nil fun _ _ => rfl)))))

theorem round_ok (s : State) (src dst rcp : Addr) (A : Nat → KState) (rc : Lane)
    (he : Env s.rd s.wr src dst rcp) (hrdi : s.gpr .rdi = src) (hrsi : s.gpr .rsi = dst)
    (hrdx : s.gpr .rdx = rcp) (hA : Lanes4 s.mem src A) (hrc : ∀ k < 4, s.mem.readW (la rcp 0 k) 64 = rc)
    (hc : ∀ x < 5, ∀ k < 4, q4 s (preg x) k = C (A k) x) :
    WP isa (.block round) s fun s' =>
      Lanes4 s'.mem dst (fun k => outState (A k) rc) ∧ Frame [⟨dst, 800⟩] s.mem s'.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.gpr .rdi = dst ∧ s'.gpr .rsi = src ∧ s'.gpr .rdx = rcp + 32 ∧
      (∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → s'.gpr r = s.gpr r) ∧
      s'.zf = some (rcp + 32 - s.gpr .rcx == 0) ∧
      ∀ x < 5, ∀ k < 4, q4 s' (preg x) k = C (outState (A k) rc) x := by
  unfold round
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (dcols_ok s A hc) fun s₂ ⟨k₂, _, d₂⟩ => ?_
  refine WP.mono (planes_ok s₂ src dst rcp A rc (by rw [k₂.rd, k₂.wr]; exact he)
    (by rw [k₂.gpr, hrdi]) (by rw [k₂.gpr, hrsi]) (by rw [k₂.gpr, hrdx]) (by rw [k₂.mem]; exact hA)
    (by rw [k₂.mem]; exact hrc) d₂) fun s₃ h₃ => ?_
  refine WP.mono (WP.and (tail_ok s₃) (tail_q4 s₃)) fun s₄ ⟨⟨e₁, e₂, e₃, e₄, e₆, e₇, e₈, e₉⟩, eq⟩ => ?_
  have hg : s₃.gpr = s.gpr := h₃.gpr.trans k₂.gpr
  refine ⟨fun i hi k hk => ?_, by rw [e₆, ← k₂.mem]; exact h₃.frame, by rw [e₇, h₃.rd, k₂.rd],
    by rw [e₈, h₃.wr, k₂.wr], by rw [e₁, hg, hrsi], by rw [e₂, hg, hrdi], by rw [e₃, hg, hrdx],
    fun r a b c d => by rw [e₄ r a b c d, hg], by rw [e₉, hg, hrdx],
    fun x hx k hk => by rw [eq, h₃.pregs (by decide) x hx k hk, C_outState _ _ hx]⟩
  rw [e₆, h₃.lanes i (by omega_arith) k hk]
  simp [outState, hi]

/-! ## The transpose of the output (`unzip4`) -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- A load of 32 bytes and an operation of it with `a`, on each lane. -/
theorem wp_vbl {op : VBinOp} {d a : XReg} {m : MemOp} {p : Addr} (hp : s.ea m = p)
    (hin : InRegions (s.rd ++ s.wr) p 32)
    (k : ∀ s', VUpd s s' d (fun i => qword (op.sse.eval (s.lane a (i / 2)) ((s.mem.readW p 256).extractLsb' (128 * (i / 2)) 128)) (i % 2)) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.vbinLoad op .l256 d a m :: is)) s Q := by
  refine WP.cons (s' := s.setV .l256 d (op.sse.eval (s.lane a 0) ((s.mem.readW p 256).extractLsb' 0 128))
    (op.sse.eval (s.lane a 1) ((s.mem.readW p 256).extractLsb' 128 128)))
    (by simp only [reduceExec, hp, State.load256, hin, ite_true, Option.map_some])
    (k _ ⟨fun i hi => ?_, fun r hr i _ => ?_, by simp, by simp, by simp, by simp⟩)
  · simp only [q4, State.lane_setV256, ite_true]
    rcases cases4 hi with rfl | rfl | rfl | rfl <;> rfl
  · simp only [q4, State.lane_setV256, ite_eq_right hr]

theorem qword_load (m : Mem) (p : Addr) {i : Nat} (hi : i < 4) :
    qword ((m.readW p 256).extractLsb' (128 * (i / 2)) 128) (i % 2) = m.readW (p + BitVec.ofNat 64 (8 * i)) 64 := by
  rw [qword, extract_extract _ _ _ _ _ (by omega_arith), show 128 * (i / 2) + 64 * (i % 2) = 8 * (8 * i) by omega_arith]
  exact readW_extract _ _ (k := 8 * i) (n := 8) (by omega_arith)

/-- `vpunpcklqdq`: the even quadwords of the two, alternately. -/
theorem wp_vlo {d a : XReg} {m : MemOp} {p : Addr} (hp : s.ea m = p) (hin : InRegions (s.rd ++ s.wr) p 32)
    (k : ∀ s', VUpd s s' d (fun i => if i % 2 = 0 then q4 s a i else s.mem.readW (p + BitVec.ofNat 64 (8 * (i - 1))) 64) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.vbinLoad .vpunpcklqdq .l256 d a m :: is)) s Q :=
  wp_vbl hp hin fun s' u => k s' ⟨fun i hi => by
    rw [u.val i hi]
    simp only [reduceVBinOpSse, reduceXBinOpEval]
    rcases cases4 hi with rfl | rfl | rfl | rfl
    · exact qword_app0 _ _
    · exact (qword_app1 _ _).trans (qword_load _ _ (i := 0) (by decide))
    · exact qword_app0 _ _
    · exact (qword_app1 _ _).trans (qword_load _ _ (i := 2) (by decide)), u.other, u.gpr, u.mem, u.rd, u.wr⟩

/-- `vpunpckhqdq`: the odd quadwords of the two, alternately. -/
theorem wp_vhi {d a : XReg} {m : MemOp} {p : Addr} (hp : s.ea m = p) (hin : InRegions (s.rd ++ s.wr) p 32)
    (k : ∀ s', VUpd s s' d (fun i => if i % 2 = 0 then q4 s a (i + 1) else s.mem.readW (p + BitVec.ofNat 64 (8 * i)) 64) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.vbinLoad .vpunpckhqdq .l256 d a m :: is)) s Q :=
  wp_vbl hp hin fun s' u => k s' ⟨fun i hi => by
    rw [u.val i hi]
    simp only [reduceVBinOpSse, reduceXBinOpEval]
    rcases cases4 hi with rfl | rfl | rfl | rfl
    · exact qword_app0 _ _
    · exact (qword_app1 _ _).trans (qword_load _ _ (i := 1) (by decide))
    · exact qword_app0 _ _
    · exact (qword_app1 _ _).trans (qword_load _ _ (i := 3) (by decide)), u.other, u.gpr, u.mem, u.rd, u.wr⟩

/-- `vperm2i128` of the low halves of the two. -/
theorem wp_vp20 {d a b : XReg}
    (k : ∀ s', VUpd s s' d (fun i => if i < 2 then q4 s a i else q4 s b (i - 2)) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vperm2i128 d a b 0x20) :: is)) s Q := by
  refine WP.cons rfl (k _ ⟨fun i hi => ?_, fun r hr i _ => ?_, VOp.exec_gpr _ _, VOp.exec_mem _ _,
    VOp.exec_rd _ _, VOp.exec_wr _ _⟩)
  · simp only [VOp.exec, q4, State.lane_setV256, ite_true]
    rcases cases4 hi with rfl | rfl | rfl | rfl <;> rfl
  · simp only [VOp.exec, q4, State.lane_setV256, ite_eq_right hr]

/-- `vperm2i128` of the high halves of the two. -/
theorem wp_vp31 {d a b : XReg}
    (k : ∀ s', VUpd s s' d (fun i => if i < 2 then q4 s a (i + 2) else q4 s b i) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vperm2i128 d a b 0x31) :: is)) s Q := by
  refine WP.cons rfl (k _ ⟨fun i hi => ?_, fun r hr i _ => ?_, VOp.exec_gpr _ _, VOp.exec_mem _ _,
    VOp.exec_rd _ _, VOp.exec_wr _ _⟩)
  · simp only [VOp.exec, q4, State.lane_setV256, ite_true]
    rcases cases4 hi with rfl | rfl | rfl | rfl <;> rfl
  · simp only [VOp.exec, q4, State.lane_setV256, ite_eq_right hr]

end

/-- Quadword `i` of the output of state `k`, at `D + e + st k`. -/
abbrev ua (D : Addr) (e st k i : Nat) : Addr := D + BitVec.ofNat 64 (e + (st * k + 8 * i))

/-- Where `unzip4` writes `L` lanes of each state. -/
def unzipR (D : Addr) (e st L : Nat) : List Region := (List.range 4).map fun k => ⟨D + BitVec.ofNat 64 (e + st * k), 8 * L⟩

/-- During `unzip4`, with the quadwords `W` of the lanes `S` written. -/
structure Unz (s₀ : State) (D : Addr) (e st L : Nat) (S : Nat → Nat → BitVec 64) (W : Nat → Nat → Prop) (s : State) : Prop where
  gpr : ∀ r, r ≠ .rax → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  fr : Frame (unzipR D e st L) s₀.mem s.mem
  out : ∀ k < 4, ∀ i < L, W k i → s.mem.readW (ua D e st k i) 64 = S k i

theorem contains_quad {R : Region} {a : Addr} (h : R.Contains a 32) {k : Nat} (hk : k < 4) : R.Contains (a + BitVec.ofNat 64 (8 * k)) 8 := by
  unfold Region.Contains at h ⊢
  bv_omega

/-- What `unzip4` needs: rows of the lanes `S` at `P + f` to read, and its output to write, apart from them. -/
structure UnzPre (s₀ : State) (P D : Addr) (f e st L : Nat) (S : Nat → Nat → BitVec 64) : Prop where
  src : ∀ i < L, ∀ k < 4, s₀.mem.readW (P + BitVec.ofNat 64 (f + (32 * i + 8 * k))) 64 = S k i
  rin : ∀ i < L, InRegions (s₀.rd ++ s₀.wr) (P + BitVec.ofNat 64 (f + 32 * i)) 32
  win : ∀ k < 4, ∀ a n, a + n ≤ 8 * L → InRegions s₀.wr (D + BitVec.ofNat 64 (e + (st * k + a))) n
  dis : ∀ r ∈ unzipR D e st L, Region.Disjoint ⟨P + BitVec.ofNat 64 f, 32 * L⟩ r
  le : 8 * L ≤ st
  lt : e + 4 * st < 2 ^ 63
  fl : f + 32 * L < 2 ^ 63

section
variable {s₀ : State} {P D : Addr} {f e st L : Nat} {S : Nat → Nat → BitVec 64} {W : Nat → Nat → Prop}

/-- A byte of the output. -/
theorem Unz.byte {s : State} (h : Unz s₀ D e st L S W s) {k q : Nat} (hk : k < 4) (hq : q < 8 * L) (hw : W k (q / 8)) :
    s.mem (D + BitVec.ofNat 64 (e + (st * k + q))) = (S k (q / 8)).extractLsb' (8 * (q % 8)) 8 := by
  rw [← h.out k hk (q / 8) (by omega_arith) hw, byte_readW _ _ (by omega_arith), Offset.add_add,
    show e + (st * k + 8 * (q / 8)) + q % 8 = e + (st * k + q) by omega_arith]

/-- A byte apart from the output. -/
theorem Unz.old {s : State} (h : Unz s₀ D e st L S W s) (hl : 8 * L ≤ st) (ht : e + 4 * st < 2 ^ 63) {a : Nat} (ha : a < 2 ^ 63)
    (hd : ∀ k < 4, a < e + st * k ∨ e + st * k + 8 * L ≤ a) : s.mem (D + BitVec.ofNat 64 a) = s₀.mem (D + BitVec.ofNat 64 a) := by
  have := h.fr.bytes (R := ⟨D + BitVec.ofNat 64 a, 1⟩) (fun r hr => ?_) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
  · rwa [BitVec.add_zero] at this
  · simp only [unzipR, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    have h4 : st * k ≤ st * 3 := Nat.mul_le_mul_left _ (by omega_arith)
    exact Offset.disjoint _ (by have := hd k hk; omega_arith) (by omega_arith) (by omega_arith)

theorem UnzPre.read (h : UnzPre s₀ P D f e st L S) {s : State} (hu : Unz s₀ D e st L S W s) {i k : Nat} (hi : i < L) (hk : k < 4) :
    s.mem.readW (P + BitVec.ofNat 64 (f + 32 * i) + BitVec.ofNat 64 (8 * k)) 64 = S k i := by
  rw [Offset.add_add, show f + 32 * i + 8 * k = f + (32 * i + 8 * k) by omega_arith, hu.fr.readW (r := ⟨P + BitVec.ofNat 64 f, 32 * L⟩) (by
    exact Offset.contains _ (by omega_arith) (by omega_arith) (by have := h.fl; omega_arith)) h.dis (by decide)]
  exact h.src i hi k hk

/-- A write of `n` quadwords of state `k`, from lane `i`. -/
theorem Unz.write (hp : UnzPre s₀ P D f e st L S) {s s' : State} (h : Unz s₀ D e st L S W s) {k i n : Nat} (hk : k < 4) (hi : i + n ≤ L)
    {v : BitVec (8 * (8 * n))} (hm : s'.mem = s.mem.writeW (ua D e st k i) v)
    (hv : ∀ j < n, s'.mem.readW (ua D e st k i + BitVec.ofNat 64 (8 * j)) 64 = S k (i + j))
    (hg : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) :
    Unz s₀ D e st L S (fun k' i' => W k' i' ∨ k' = k ∧ i ≤ i' ∧ i' < i + n) s' := by
  have hl := hp.le
  have ht := hp.lt
  have h4 : st * k ≤ st * 3 := Nat.mul_le_mul_left _ (by omega_arith)
  have hw : 8 * (8 * n) / 8 = 8 * n := by omega_arith
  refine ⟨fun r hr => (hg r hr).trans (h.gpr r hr), hrd.trans h.rd, hwr.trans h.wr, ?_, fun k' hk' i' hi' hc => ?_⟩
  · rw [hm]
    refine h.fr.writeW (r := ⟨D + BitVec.ofNat 64 (e + st * k), 8 * L⟩) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) _ ?_
    rw [hw]
    exact Offset.contains _ (by omega_arith) (by omega_arith) (by omega_arith)
  · by_cases c : k' = k ∧ i ≤ i' ∧ i' < i + n
    · obtain ⟨rfl, h₁, h₂⟩ := c
      have := hv (i' - i) (by omega_arith)
      rwa [Offset.add_add, show e + (st * k' + 8 * i) + 8 * (i' - i) = e + (st * k' + 8 * i') by omega_arith,
        Nat.add_sub_cancel' h₁] at this
    · rw [hm, Mem.readW_writeW_sep ?_ (by decide), h.out k' hk' i' hi' (hc.resolve_right c)]
      rw [hw]
      refine Offset.sep _ ?_ (by have : st * k' ≤ st * 3 := Nat.mul_le_mul_left _ (by omega_arith); omega_arith) (by omega_arith)
      rcases Nat.lt_trichotomy k' k with hh | rfl | hh
      · have : st * (k' + 1) ≤ st * k := Nat.mul_le_mul_left _ hh
        rw [Nat.mul_succ] at this
        omega_arith
      · omega_arith
      · have : st * (k + 1) ≤ st * k' := Nat.mul_le_mul_left _ hh
        rw [Nat.mul_succ] at this
        omega_arith

theorem Unz.vec (hp : UnzPre s₀ P D f e st L S) {s s' : State} (h : Unz s₀ D e st L S W s) {k i : Nat} (hk : k < 4) (hi : i + 4 ≤ L)
    {y : XReg} (hm : s'.mem = s.mem.writeW (ua D e st k i) (s.ymm y)) (hy : ∀ j < 4, q4 s y j = S k (i + j))
    (hg : s'.gpr = s.gpr) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) :
    Unz s₀ D e st L S (fun k' i' => W k' i' ∨ k' = k ∧ i ≤ i' ∧ i' < i + 4) s' :=
  h.write hp hk hi (n := 4) hm (fun j hj => by rw [hm, readW_write256 _ _ _ hj, q4_ymm _ _ hj, hy j hj]) (fun _ _ => congrFun hg _) hrd hwr

theorem Unz.keepV {s s' : State} (h : Unz s₀ D e st L S W s) {d : XReg} {v : Nat → BitVec 64} (u : VUpd s s' d v) : Unz s₀ D e st L S W s' :=
  ⟨fun r hr => by rw [u.gpr]; exact h.gpr r hr, u.rd.trans h.rd, u.wr.trans h.wr, by rw [u.mem]; exact h.fr, by rw [u.mem]; exact h.out⟩

theorem Unz.mono {W' : Nat → Nat → Prop} {s : State} (h : Unz s₀ D e st L S W s) (hw : ∀ k < 4, ∀ i < L, W' k i → W k i) :
    Unz s₀ D e st L S W' s := ⟨h.gpr, h.rd, h.wr, h.fr, fun k hk i hi c => h.out k hk i hi (hw k hk i hi c)⟩

variable {p d : Reg} {so o : Nat} {A B : Addr}

theorem tr4_ok (hp : UnzPre s₀ P D f e st L S) (hpa : p ≠ .rax) (hda : d ≠ .rax) (hsp : ∀ x, s₀.gpr p + BitVec.ofNat 64 (so + x) = P + BitVec.ofNat 64 (f + x))
    (hdp : ∀ x, s₀.gpr d + BitVec.ofNat 64 (o + x) = D + BitVec.ofNat 64 (e + x)) {i : Nat} (hi : i + 4 ≤ L) {s : State}
    (h : Unz s₀ D e st L S (fun _ j => j < i) s) :
    WP isa (.block (tr4 p d so o st i)) s (Unz s₀ D e st L S fun _ j => j < i + 4) := by
  have ha : ∀ {W} {t : State}, Unz s₀ D e st L S W t → ∀ x, t.ea (at_ p (so + x)) = P + BitVec.ofNat 64 (f + x) := fun h x => by
    rw [ea_at, h.gpr p hpa, hsp]
  have hb : ∀ {W} {t : State}, Unz s₀ D e st L S W t → ∀ x, t.ea (at_ d (o + x)) = D + BitVec.ofNat 64 (e + x) := fun h x => by
    rw [ea_at, h.gpr d hda, hdp]
  have hr : ∀ {W} {t : State}, Unz s₀ D e st L S W t → ∀ j < L, InRegions (t.rd ++ t.wr) (P + BitVec.ofNat 64 (f + 32 * j)) 32 := fun h j hj => by
    rw [h.rd, h.wr]; exact hp.rin j hj
  have hw : ∀ {W} {t : State}, Unz s₀ D e st L S W t → ∀ k < 4, InRegions t.wr (ua D e st k i) 32 := fun h k hk => by
    rw [h.wr]; exact hp.win k hk _ _ (by omega_arith)
  refine wp_vld (ha h _) (hr h i (by omega_arith)) fun s₁ u₁ => ?_
  have h₁ := h.keepV u₁
  refine wp_vld (ha h₁ _) (hr h₁ (i + 2) (by omega_arith)) fun s₂ u₂ => ?_
  have h₂ := h₁.keepV u₂
  refine wp_vlo (ha h₂ _) (hr h₂ (i + 1) (by omega_arith)) fun s₃ u₃ => ?_
  have h₃ := h₂.keepV u₃
  refine wp_vhi (ha h₃ _) (hr h₃ (i + 1) (by omega_arith)) fun s₄ u₄ => ?_
  have h₄ := h₃.keepV u₄
  refine wp_vlo (ha h₄ _) (hr h₄ (i + 3) (by omega_arith)) fun s₅ u₅ => ?_
  have h₅ := h₄.keepV u₅
  refine wp_vhi (ha h₅ _) (hr h₅ (i + 3) (by omega_arith)) fun s₆ u₆ => ?_
  have h₆ := h₅.keepV u₆
  refine wp_vp20 fun s₇ u₇ => wp_vp31 fun s₈ u₈ => wp_vp20 fun s₉ u₉ => wp_vp31 fun t u => ?_
  have ht := (((h₆.keepV u₇).keepV u₈).keepV u₉).keepV u
  -- The registers after the reads: even and odd quadwords of rows `i`, `i + 1` and of `i + 2`, `i + 3`.
  have a0 : ∀ k < 4, q4 s₂ .xmm0 k = S k i := fun k hk => by
    rw [u₂.other _ (by decide) k hk, u₁.val k hk]; exact hp.read h (by omega_arith) hk
  have a1 : ∀ k < 4, q4 s₄ .xmm1 k = S k (i + 2) := fun k hk => by
    rw [u₄.other _ (by decide) k hk, u₃.other _ (by decide) k hk, u₂.val k hk]; exact hp.read h₁ (by omega_arith) hk
  have b2 : ∀ k < 4, q4 s₆ .xmm2 k = if k % 2 = 0 then S k i else S (k - 1) (i + 1) := fun k hk => by
    rw [u₆.other _ (by decide) k hk, u₅.other _ (by decide) k hk, u₄.other _ (by decide) k hk, u₃.val k hk, a0 k hk,
      hp.read h₂ (by omega_arith) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk)]
  have b0 : ∀ k < 4, q4 s₆ .xmm0 k = if k % 2 = 0 then S (k + 1) i else S k (i + 1) := fun k hk => by
    rw [u₆.other _ (by decide) k hk, u₅.other _ (by decide) k hk, u₄.val k hk, hp.read h₃ (by omega_arith) hk]
    split
    · rw [u₃.other _ (by decide) _ (by omega_arith), a0 _ (by omega_arith)]
    · rfl
  have b3 : ∀ k < 4, q4 s₆ .xmm3 k = if k % 2 = 0 then S k (i + 2) else S (k - 1) (i + 3) := fun k hk => by
    rw [u₆.other _ (by decide) k hk, u₅.val k hk, a1 k hk, hp.read h₄ (by omega_arith) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk)]
  have b1 : ∀ k < 4, q4 s₆ .xmm1 k = if k % 2 = 0 then S (k + 1) (i + 2) else S k (i + 3) := fun k hk => by
    rw [u₆.val k hk, hp.read h₅ (by omega_arith) hk]
    split
    · rw [u₅.other _ (by decide) _ (by omega_arith), a1 _ (by omega_arith)]
    · rfl
  have c4 : ∀ j < 4, q4 t .xmm4 j = S 0 (i + j) := fun j hj => by
    rw [u.other _ (by decide) j hj, u₉.other _ (by decide) j hj, u₈.other _ (by decide) j hj, u₇.val j hj]
    rcases cases4 hj with rfl | rfl | rfl | rfl
    · exact b2 0 (by decide)
    · exact b2 1 (by decide)
    · exact b3 0 (by decide)
    · exact b3 1 (by decide)
  have c2 : ∀ j < 4, q4 t .xmm2 j = S 2 (i + j) := fun j hj => by
    rw [u.other _ (by decide) j hj, u₉.other _ (by decide) j hj, u₈.val j hj]
    rcases cases4 hj with rfl | rfl | rfl | rfl
    · exact (u₇.other _ (by decide) 2 (by decide)).trans (b2 2 (by decide))
    · exact (u₇.other _ (by decide) 3 (by decide)).trans (b2 3 (by decide))
    · exact (u₇.other _ (by decide) 2 (by decide)).trans (b3 2 (by decide))
    · exact (u₇.other _ (by decide) 3 (by decide)).trans (b3 3 (by decide))
  have d0 : ∀ j < 4, q4 s₈ .xmm0 j = q4 s₆ .xmm0 j := fun j hj => by rw [u₈.other _ (by decide) j hj, u₇.other _ (by decide) j hj]
  have d1 : ∀ j < 4, q4 s₈ .xmm1 j = q4 s₆ .xmm1 j := fun j hj => by rw [u₈.other _ (by decide) j hj, u₇.other _ (by decide) j hj]
  have c3 : ∀ j < 4, q4 t .xmm3 j = S 1 (i + j) := fun j hj => by
    rw [u.other _ (by decide) j hj, u₉.val j hj]
    rcases cases4 hj with rfl | rfl | rfl | rfl
    · exact (d0 0 (by decide)).trans (b0 0 (by decide))
    · exact (d0 1 (by decide)).trans (b0 1 (by decide))
    · exact (d1 0 (by decide)).trans (b1 0 (by decide))
    · exact (d1 1 (by decide)).trans (b1 1 (by decide))
  have c0 : ∀ j < 4, q4 t .xmm0 j = S 3 (i + j) := fun j hj => by
    rw [u.val j hj]
    rcases cases4 hj with rfl | rfl | rfl | rfl
    · exact (u₉.other _ (by decide) 2 (by decide)).trans ((d0 2 (by decide)).trans (b0 2 (by decide)))
    · exact (u₉.other _ (by decide) 3 (by decide)).trans ((d0 3 (by decide)).trans (b0 3 (by decide)))
    · exact (u₉.other _ (by decide) 2 (by decide)).trans ((d1 2 (by decide)).trans (b1 2 (by decide)))
    · exact (u₉.other _ (by decide) 3 (by decide)).trans ((d1 3 (by decide)).trans (b1 3 (by decide)))
  refine wp_vst (hb ht _) (hw ht 0 (by decide)) fun t₁ g₁ q₁ m₁ r₁ w₁ => ?_
  have e₁ := ht.vec hp (k := 0) (by decide) hi m₁ c4 g₁ r₁ w₁
  refine wp_vst (hb e₁ _) (hw e₁ 2 (by decide)) fun t₂ g₂ q₂ m₂ r₂ w₂ => ?_
  have e₂ := e₁.vec hp (k := 2) (by decide) hi m₂ (fun j hj => (q₁ _ j).trans (c2 j hj)) g₂ r₂ w₂
  refine wp_vst (hb e₂ _) (hw e₂ 1 (by decide)) fun t₃ g₃ q₃ m₃ r₃ w₃ => ?_
  have e₃ := e₂.vec hp (k := 1) (by decide) hi m₃ (fun j hj => (q₂ _ j).trans ((q₁ _ j).trans (c3 j hj))) g₃ r₃ w₃
  refine wp_vst (hb e₃ _) (hw e₃ 3 (by decide)) fun t₄ g₄ q₄ m₄ r₄ w₄ => wp_nil ?_
  have e₄ := e₃.vec hp (k := 3) (by decide) hi m₄ (fun j hj => (q₃ _ j).trans ((q₂ _ j).trans ((q₁ _ j).trans (c0 j hj)))) g₄ r₄ w₄
  exact e₄.mono fun k hk j _ hj => by omega_arith

/-- The first `4 g + 1` lanes of each state. -/
theorem unzip4_ok {g : Nat} (hp : UnzPre s₀ P D f e st (4 * g + 1) S) (hpa : p ≠ .rax) (hda : d ≠ .rax)
    (hsp : ∀ x, s₀.gpr p + BitVec.ofNat 64 (so + x) = P + BitVec.ofNat 64 (f + x))
    (hdp : ∀ x, s₀.gpr d + BitVec.ofNat 64 (o + x) = D + BitVec.ofNat 64 (e + x)) :
    WP isa (.block (unzip4 p d so o st g)) s₀ (Unz s₀ D e st (4 * g + 1) S fun _ _ => True) := by
  unfold unzip4
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun j s => Unz s₀ D e st (4 * g + 1) S (fun _ i => i < 4 * j) s)
    (fun j s hj h => tr4_ok hp hpa hda hsp hdp (show 4 * j + 4 ≤ 4 * g + 1 by omega_arith) h) g (Nat.le_refl _) s₀
    ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩) fun s₁ h₁ => ?_
  refine WP.mono (wp_range_flatMap (M := isa) (fun k s => Unz s₀ D e st (4 * g + 1) S (fun k' i => i < 4 * g ∨ k' < k) s)
    (fun k s hk h => ?_) 4 (Nat.le_refl _) s₁ (h₁.mono fun _ _ _ _ h => h.resolve_right (Nat.not_lt_zero _))) fun _ h =>
      h.mono fun _ hk _ _ _ => .inr hk
  refine wp_movm (a := P + BitVec.ofNat 64 (f + 32 * (4 * g)) + BitVec.ofNat 64 (8 * k))
    (by rw [ea_at, h.gpr p hpa, hsp, Offset.add_add, Nat.add_assoc])
    (by
      rw [h.rd, h.wr]
      obtain ⟨R, hR, c⟩ := hp.rin (4 * g) (by omega_arith)
      exact ⟨R, hR, contains_quad c hk⟩) fun s₂ u₂ => ?_
  refine wp_store (a := ua D e st k (4 * g)) (by rw [ea_at, u₂.other _ hda, h.gpr d hda, hdp])
    (by rw [u₂.wr, h.wr]; exact hp.win k hk _ _ (by omega_arith)) fun s₃ g₃ m₃ r₃ w₃ => wp_nil ?_
  have hm : s₃.mem = s.mem.writeW (ua D e st k (4 * g)) (S k (4 * g)) := by
    rw [m₃, u₂.mem, u₂.gpr, hp.read h (by omega_arith) hk]
  exact (h.write hp hk (i := 4 * g) (n := 1) (Nat.le_refl _) hm (fun j hj => by
    obtain rfl : j = 0 := by omega_arith
    rw [hm, BitVec.add_zero]
    exact Mem.readW_writeW_self64 _ _ _) (fun r hr => by rw [g₃, u₂.other r hr]) (r₃.trans u₂.rd) (w₃.trans u₂.wr)).mono
      fun k' _ i _ c => by omega_arith

end

end VG.Proof.Sha3.X86_64.X4
