module

import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Copy
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.Depth
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Base
public import VerifiedGarbage.Proof.MlDsa.Sign.Iter
public import VerifiedGarbage.Proof.MlDsa.MatrixKey
public import VerifiedGarbage.Proof.MlDsa.RowsContract
public import VerifiedGarbage.Proof.MlDsa.Sign.Setup
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.TCB.Code
public import VerifiedGarbage.Proof.Framework.RelCT

/-! # Immutable canonical polynomials across shared-kernel phases -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr)

/-- The polynomials `f 0`, …, `f (count - 1)` at `x21`, which no write reaches; and `K`, what else is
known of the key that has them. -/
structure ReadCache (K : Prop) (count S : Nat) (f : Nat → Poly) (s : State) : Prop where
  fact : K
  small : count < 2 ^ 22
  fit : (s.gpr .x21).toNat + 1024 * count ≤ 2 ^ 64
  readable : Covers [⟨s.gpr .x21, 1024 * count⟩] (s.rd ++ s.wr)
  writable : ∀ R ∈ s.wr, (⟨s.gpr .x21, 1024 * count⟩ : Region).Disjoint R
  stack : (⟨s.gpr .x21, 1024 * count⟩ : Region).Disjoint (below s.sp S)
  values : ∀ i < count, PolyIs s.mem (pa s (.x21, 1024 * i)) (f i)

theorem ReadCache.inR {K : Prop} {count S : Nat} {f : Nat → Poly} {s : State}
    (h : ReadCache K count S f s) {i : Nat} (hi : i < count) :
    InRegions (s.rd ++ s.wr) (pa s (.x21, 1024 * i)) 1024 := by
  have hr : InRegions (s.rd ++ s.wr) (s.gpr .x21) (1024 * count) :=
    h.readable _ _ ⟨_, by simp, Region.contains_self _ _⟩
  exact inRegions_sub hr (by omega_using [hi]) (by have := h.small; omega_using [this])

theorem ReadCache.apart_write {K : Prop} {count S : Nat} {f : Nat → Poly} {s : State}
    (h : ReadCache K count S f s) {p : Addr} {n : Nat} (hp : InRegions s.wr p n) :
    (⟨s.gpr .x21, 1024 * count⟩ : Region).Disjoint ⟨p, n⟩ := by
  obtain ⟨R, hR, hp⟩ := hp
  intro a ha hb
  apply h.writable R hR a ha
  apply hp.byte
  change (a - p).toNat + 1 ≤ n at hb
  omega_using [hb]

theorem ReadCache.slice_sub {K : Prop} {count S : Nat} {f : Nat → Poly} {s : State}
    (_h : ReadCache K count S f s) {i : Nat} (hi : i < count) :
    Region.Sub ⟨pa s (.x21, 1024 * i), 1024⟩ ⟨s.gpr .x21, 1024 * count⟩ :=
  Offset.sub_base _ (by omega_using [hi])

theorem ReadCache.step {K : Prop} {count S : Nat} {f : Nat → Poly} {s t : State}
    (h : ReadCache K count S f s) {ws : List (Ptr × Nat)} (hp : PPostB S s t ws)
    (hw : ∀ w ∈ ws, InRegions s.wr (pa s w.1) w.2) : ReadCache K count S f t := by
  have h21 := hp.bs .x21 (by decide)
  have hd : ∀ R ∈ ws.map (toR s) ++ [below s.sp S],
      (⟨s.gpr .x21, 1024 * count⟩ : Region).Disjoint R := by
    intro R hR
    rcases List.mem_append.mp hR with hR | hR
    · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hR
      exact h.apart_write (hw w hw')
    · obtain rfl := List.mem_singleton.mp hR
      exact h.stack
  refine ⟨h.fact, h.small, by rw [h21]; exact h.fit, ?_, ?_, ?_, ?_⟩
  · simpa only [h21, hp.rd, hp.wr] using h.readable
  · simpa only [h21, hp.wr] using h.writable
  · simpa only [h21, hp.sp] using h.stack
  · intro i hi
    rw [hp.pa (p := (.x21, 1024 * i)) (show Reg.x21 ∈ keptRegs by decide)]
    exact VG.Proof.MlDsa.Verify.polyIs_frame hp.frame
      (fun R hR => (hd R hR).sub_left (h.slice_sub hi)) (h.values i hi)

theorem ReadCache.exec {K : Prop} {count S : Nat} {f : Nat → Poly} {s t : State}
    {code : Prog isa} {tr : List Leak} (h : ReadCache K count S f s)
    (he : Exec isa code s tr t) (hd : 16 * code.aarch64Depth ≤ S) (hS : S < 2 ^ 64)
    (h21 : t.gpr .x21 = s.gpr .x21) : ReadCache K count S f t := by
  have hf := Frame.below_mono (VG.AArch64.Exec.frameSp he (by omega_using [hd, hS])) hd hS
  obtain ⟨hr, hw, hsp⟩ := VG.AArch64.Exec.rdwr he
  have hdisj : ∀ R ∈ s.wr ++ [below s.sp S],
      (⟨s.gpr .x21, 1024 * count⟩ : Region).Disjoint R := by
    intro R hR
    rcases List.mem_append.mp hR with hR | hR
    · exact h.writable R hR
    · obtain rfl := List.mem_singleton.mp hR
      exact h.stack
  refine ⟨h.fact, h.small, by rw [h21]; exact h.fit, ?_, ?_, ?_, ?_⟩
  · simpa only [h21, hr, hw] using h.readable
  · simpa only [h21, hw] using h.writable
  · simpa only [h21, hsp] using h.stack
  · intro i hi
    simp only [pa, h21]
    exact VG.Proof.MlDsa.Verify.polyIs_frame hf
      (fun R hR => (hdisj R hR).sub_left (h.slice_sub hi)) (h.values i hi)

theorem WP.optionalCache {K : Prop} {count S : Nat} {f : Nat → Poly} {s : State}
    {code : Prog isa} {post : State → Prop} (hwp : WP isa code s post)
    (hcache : s.gpr .x22 ≠ 0 → ReadCache K count S f s)
    (hd : 16 * code.aarch64Depth ≤ S) (hS : S < 2 ^ 64)
    (h21 : ∀ t, post t → t.gpr .x21 = s.gpr .x21)
    (h22 : ∀ t, post t → t.gpr .x22 = s.gpr .x22) :
    WP isa code s fun t => post t ∧ (t.gpr .x22 ≠ 0 → ReadCache K count S f t) := by
  obtain ⟨tr, t, he, hp⟩ := hwp
  refine ⟨tr, t, he, hp, ?_⟩
  intro hn
  have hprev : s.gpr .x22 ≠ 0 := by rwa [h22 t hp] at hn
  exact (hcache hprev).exec he hd hS (h21 t hp)

theorem ReadCache.copy_poly {K : Prop} {count S : Nat} {f : Nat → Poly} {s : State}
    (cache : ReadCache K count S f s) {dst : Ptr} (hd : dst.1 ∈ keptRegs)
    (hw : InRegions s.wr (pa s dst) 1024) {i : Nat} (hi : i < count) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.copy dst (.x21, 1024 * i) 1024) s fun t =>
      PPostB S s t [(dst, 1024)] ∧ t.gpr .x24 = s.gpr .x24 ∧
      ReadCache K count S f t ∧ PolyIs t.mem (pa t dst) (f i) := by
  have hsep := (cache.apart_write hw).sub_left (cache.slice_sub hi)
  refine WP.mono (copy_core (n := 64) (by decide) (by decide) hd
    (show Reg.x21 ∈ keptRegs by decide) s (cache.inR hi) hw hsep)
    fun t ⟨hb, hf, hk⟩ => ?_
  have ht : PPostB S s t [(dst, 1024)] := postB_of_keep hk (by decide) hf
  refine ⟨ht, hk.get .x24, cache.step ht ?_, ?_⟩
  · intro w hw'
    obtain rfl := List.mem_singleton.mp hw'
    exact hw
  · rw [ht.pa hd]
    exact VG.Proof.MlDsa.PreparedKey.polyIs_of_copy hb (cache.values i hi)

/-! ## The rows of a matrix key -/

/-- The polynomials of the rows of a matrix key, in order: row `r` is `T r`, then `A r 0, …, A r (ℓ - 1)`. -/
def rowF (p : Params) (T : Nat → Poly) (A : Nat → Nat → Poly) (i : Nat) : Poly :=
  if i % (p.ℓ + 1) = 0 then T (i / (p.ℓ + 1)) else A (i / (p.ℓ + 1)) (i % (p.ℓ + 1) - 1)

theorem rowF_zero (p : Params) (T : Nat → Poly) (A : Nat → Nat → Poly) (r : Nat) :
    rowF p T A ((p.ℓ + 1) * r + 0) = T r := by
  rw [rowF, Nat.add_zero, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  rfl

theorem rowF_succ (p : Params) (T : Nat → Poly) (A : Nat → Nat → Poly) (r : Nat) {j : Nat} (hj : j < p.ℓ) :
    rowF p T A ((p.ℓ + 1) * r + (j + 1)) = A r j := by
  have hl : j + 1 < p.ℓ + 1 := by omega_using [hj]
  rw [rowF, Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hl]
  rfl

theorem rowIdx_lt {p : Params} {r i : Nat} (hr : r < p.k) (hi : i < p.ℓ + 1) :
    (p.ℓ + 1) * r + i < p.k * (p.ℓ + 1) := by
  have h : (p.ℓ + 1) * (r + 1) ≤ (p.ℓ + 1) * p.k := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p.ℓ + 1) p.k] at h
  omega_using [h, hi]

theorem rowF_ext {p : Params} {T T' : Nat → Poly} {A : Nat → Nat → Poly} (h : ∀ r < p.k, T r = T' r) {i : Nat}
    (hi : i < p.k * (p.ℓ + 1)) : rowF p T A i = rowF p T' A i := by
  simp only [rowF, h _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi))]

/-- The rows of a matrix key, in order. -/
theorem rowF_of {p : Params} {T : Nat → Poly} {A : Nat → Nat → Poly} {m : Mem} {rows : Addr}
    (h : MatrixKey.MRows p T A m rows) : ∀ i < p.k * (p.ℓ + 1),
      PolyIs m (rows + BitVec.ofNat 64 (1024 * i)) (rowF p T A i) := fun i hi => by
  have hr : i / (p.ℓ + 1) < p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hm := Nat.mod_lt i (Nat.succ_pos p.ℓ)
  have e := Nat.div_add_mod i (p.ℓ + 1)
  generalize i / (p.ℓ + 1) = r at hr e
  generalize i % (p.ℓ + 1) = c at hm e
  subst e
  cases c with
  | zero => rw [rowF_zero]; exact (h r hr).1
  | succ j =>
    have hj : j < p.ℓ := Nat.lt_of_succ_lt_succ hm
    rw [rowF_succ p T A r hj, ← Nat.add_assoc, Nat.add_right_comm]
    exact (h r hr).2 j hj

/-- The matrix `Â` of `ρ` is sampled within `maxBounds`. -/
def MatrixOk (p : Params) (ρ : List Byte) : Prop :=
  ∀ r < p.k, ∀ s < p.ℓ, rejNTTPoly maxBounds.rejNTT (Sign.aSeed ρ r s) = some (Sign.aF maxBounds.rejNTT ρ r s)

/-- The rows of a matrix key, with the entries of `Â` as functions of `ρ`. -/
theorem rows_values {p : Params} {ρ : List Byte} {ts : List Poly} {m : Mem} {rows : Addr}
    (h : MatrixRows p ρ ts m rows) : MatrixOk p ρ ∧ ∀ i < p.k * (p.ℓ + 1),
      PolyIs m (rows + BitVec.ofNat 64 (1024 * i))
        (rowF p (fun r => ts[r]!) (Sign.aF maxBounds.rejNTT ρ) i) := by
  obtain ⟨A, hA, hR⟩ := MatrixKey.rows_of h
  have e : ∀ r < p.k, ∀ s < p.ℓ, Sign.aF maxBounds.rejNTT ρ r s = A r s := fun r hr s hs => by
    have := hA r hr s hs
    change rejNTTPoly maxBounds.rejNTT (Sign.aSeed ρ r s) = _ at this
    rw [Sign.aF, this, Option.getD_some]
  refine ⟨fun r hr s hs => ?_, rowF_of fun r hr => ⟨(hR r hr).1, fun s hs => ?_⟩⟩
  · rw [e r hr s hs]; exact hA r hr s hs
  · rw [e r hr s hs]; exact (hR r hr).2 s hs

abbrev cacheCopyHint : VG.Taint.Hint AArch64.Taint.T :=
  .seq (AArch64.Taint.ofRegs [.x0, .x1, .x2, .x21, .x26]) (.block [])
    (.loop (AArch64.Taint.ofRegs [.x0, .x1, .x2, .x21, .x26]) (.block []))

theorem copy_cache_check (od os : Nat) {bytes : Nat} (h0 : bytes ≠ 0) :
    taint.check (AArch64.Taint.ofRegs [.x21, .x26])
      (Impl.MlDsa.AArch64.PreparedKey.copy (.x26, od) (.x21, os) bytes) cacheCopyHint =
      some (AArch64.Taint.ofRegs [.x0, .x1, .x2, .x21, .x26]) := by
  dsimp only [Impl.MlDsa.AArch64.PreparedKey.copy, cacheCopyHint,
    Impl.MlDsa.AArch64.Call.lea, Impl.MlDsa.AArch64.Call.movV]
  rw [ite_eq_right h0]
  (repeat' split) <;> rfl

theorem copy_cache_tr (od os : Nat) {bytes : Nat} (h0 : bytes ≠ 0) :
    RelCT isa (SameIn [.x21, .x26])
      (Impl.MlDsa.AArch64.PreparedKey.copy (.x26, od) (.x21, os) bytes)
      (SameIn [.x21, .x26]) := by
  intro x y tx ty x' y' h ex ey
  have ha : AArch64.Taint.Agree (AArch64.Taint.ofRegs [.x21, .x26]) x y :=
    ⟨h.2, fun r hr => h.1 r (AArch64.Taint.mem_ofRegs.mp hr)⟩
  obtain ⟨ht, hp⟩ := VG.Taint.check_sound (copy_cache_check od os h0) ha ex ey
  exact ⟨ht, (fun r hr => hp.2 r (by simpa using
    (show r ∈ ([.x0, .x1, .x2, .x21, .x26] : List Reg) by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp))), hp.1⟩

end VG.Proof.MlDsa.AArch64.PreparedKey
