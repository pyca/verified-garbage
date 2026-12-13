module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

-- separate module: the kernel's checks of the sum's blocks, which no change to the loop's proof should repeat
/-!
# P-384 on x86-64 with AVX512_IFMA: the sum of the comb of four rounds

`hsum4` (`Impl/Fe48/X86_64/P384HComb4.lean`) is `Comb.lean`'s `hsum` on the
accumulators of plain `ZZ` and `ZZZ`, the second doubled by the passes'
doubling (`pre2`, which puts the first in slot `SA`; `part2b` puts the
second in slot `SB`), with `ρ`
multiplying `ZZ₁ ZZ₂` rather than `R²` (`sum2k`, `sum3k`, `sum4k`): the sum
`(X, Y, Z)` of the first accumulator and twice the second is
`(X Z³, Y Z², ρ Z⁵)`, which the conversion (`toR`) makes `ρ` times its
projective coordinates.

The sum runs on halves in slots from `SLOTS`, which it reads from the slots
from `W4` (`geoS`); its products are `P384Comb.lean`'s (`par0`, `mok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Sum4

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P384 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.Wide (WideOk SumOk DblOk uK uM uX ldO dK dB u0O u1O dP dR dX)
open VG.Proof.Fe48.X86_64.P384.Comb (geo mok)
open VG.Impl.Fe48.X86_64.P384.HComb4 (sum2k sum3k sum4k)
open VG.Spec.P384 (p)

/-- The sum's halves: in slots from `SLOTS`, from those from `W4`. -/
def geoS : Wide.Geo := ⟨2240, 1056, 4096, 3296⟩

theorem wokS : WideOk par0 p 8 [(3264, 32)] geoS 102 (carI ++ sqrI) (car2I ++ mulI) (car2Z ++ mulZ) where
  ok := by constructor <;> decide
  madd := mok
  ctx hl hs h10 hk := ctxG_ok (A := .ifma) hs (by omega) h10 hk (by decide) (fun _ h => absurd h List.not_mem_nil)
  m1 := by kernel_rfl
  m2 := by kernel_rfl
  m3 := by kernel_rfl
  m4 := by kernel_rfl
  mz := by kernel_rfl
  q := by decide
  l := by decide

/-! ## The blocks of the sum

`sum0` and `sum1` as `Wide.lean`'s (`u0O`, `u1O`); then, after
`[P², R², ZZ₁ ZZ₂, ZZZ₁ ZZZ₂]`, `[P, ZZ₁ ZZ₂, U₁, ZZ₁ ZZ₂]` by `[P², ρ, P², P²]`,
slot `SA` keeping `P²`, `R²` and `ZZZ₁ ZZZ₂`; then `[R, S₁, ZZZ₁ ZZZ₂, ρ ZZ₁ ZZ₂]`
by `[U₁ P² - X, P³, P³, P²]`, slot `SB` keeping `X` and `ZZ = ZZ₁ ZZ₂ P²`; then
`[X, Y, ρ ZZ, ZZ]` by `[ZZZ, ZZ, ZZZ, ZZZ]`. -/

def u2K (n q : Nat) : List Out := [⟨0, 0, t1 6⟩, ⟨0, 1, t1 2⟩, ⟨0, 2, t1 4⟩, ⟨0, 3, t1 2⟩, ⟨n, 0, t1 0⟩, ⟨n, 1, t1 8⟩, ⟨n, 2, t1 0⟩, ⟨n, 3, t1 0⟩,
  ⟨q + n, 0, t1 0⟩, ⟨q + n, 1, t1 1⟩, ⟨q + n, 3, t1 3⟩, ⟨q + 3 * n, 1, t1 5⟩, ⟨q, 1, t1 7⟩]
def u3K (n q : Nat) : List Out := [⟨0, 0, t1 8⟩, ⟨0, 1, t1 7⟩, ⟨0, 2, t1 6⟩, ⟨0, 3, t1 1⟩, ⟨n, 0, [⟨2, 3, false⟩, ⟨5, 1, true⟩, ⟨0, 1, false⟩]⟩, ⟨n, 1, t1 0⟩,
  ⟨n, 2, t1 0⟩, ⟨n, 3, t1 4⟩, ⟨q + 2 * n, 0, [⟨5, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 2, true⟩]⟩, ⟨q + 2 * n, 3, t1 3⟩]
def u4K (n : Nat) : List Out := [⟨0, 0, t1 4⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩]⟩, ⟨0, 2, t1 3⟩, ⟨0, 3, t1 5⟩, ⟨n, 0, t1 2⟩, ⟨n, 1, t1 5⟩, ⟨n, 2, t1 2⟩, ⟨n, 3, t1 2⟩]
def uB4 (n q base : Nat) : List Blk := [.lin (u2K n q) (sum2k n base), .mul, .lin (u3K n q) (sum3k n base), .mul, .lin (u4K n) (sum4k n base), .mul]

theorem runB4 : Run par0 8 8 [(3264, 32)] (uM 8 102 ++ ([⟨8, 1, 1⟩] : List Ent)) (uB4 8 102 geoS.n) one4 := by decide +kernel

theorem narS : Wide.nar geoS ((List.range 8).map fun i => ld true 8 geoS.w i SA i) = some ((List.range 8).map fun i => ld false 8 geoS.n i SA i) := by
  kernel_rfl

/-- The sum as the code leaves it: `(X Z³, Y Z², ρ Z⁵)`, and `Z⁵`. -/
def sXk {m : Nat} [NeZero m] (ρ : Fin m) (A : J3 m) (i : Nat) : Fin m :=
  match i with
  | 0 => A.X * (A.Z * A.Z * A.Z)
  | 1 => A.Y * (A.Z * A.Z)
  | 2 => ρ * (A.Z * A.Z * (A.Z * A.Z * A.Z))
  | _ => A.Z * A.Z * (A.Z * A.Z * A.Z)

open VG.Proof.Fe48.X86_64.Wide (uA) in
theorem sumX4 {m : Nat} [NeZero m] (n q base : Nat) (ρ : Fin m) (A B : J3 m) {x : Nat → Fin m} (h : ∀ i < 8, x i = seqX (uX 1 A B) (uA n q base) i) (h8 : x 8 = ρ) :
    ∀ i < 4, seqX x (uB4 n q base) i = sXk ρ (A.add B) i := fun i hi => by
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨X', Y', Z'⟩ := B
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  clear h
  simp only [uA, seqX, Blk.val, outX, u0O, u1O, t1, dP, dR, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, uX, cX, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
    ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul] at h0 h1 h2 h3 h4 h5 h6 h7
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  all_goals
    simp only [uB4, seqX, Blk.val, outX, u2K, u3K, u4K, t1, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul, h0, h1, h2, h3, h4, h5, h6, h7, h8, sXk, J3.add, jacAddF]
  all_goals grind -lia

/-! ## Runs of loads, and the stores of the second half -/

theorem wp_and {c : Prog isa} {s : State} {Q R : State → Prop} (h : WP isa c s Q) (hR : ∀ t s', Exec isa c s t s' → R s') : WP isa c s fun u => Q u ∧ R u := by
  obtain ⟨t, s', he, q⟩ := h; exact ⟨t, s', he, q, hR t s' he⟩

theorem ld_mem (n w i : Nat) {s s₁ : State} (e : exec (ld true n w i SA i) s = some s₁) : s₁.mem = s.mem := by
  change (State.load512 _ _).map _ = _ at e
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
  unfold State.setVz
  split <;> rfl

/-- Vector loads keep the memory. -/
theorem lds_mem (n w : Nat) : ∀ (l : List Nat) {s s' : State} {t : List Leak}, execBlock isa (l.map fun i => ld true n w i SA i) s = some (s', t) → s'.mem = s.mem
  | [], s, s', t, h => by cases h; rfl
  | i :: l, s, s', t, h => by
    rw [List.map_cons, execBlock] at h
    split at h
    · cases h
    · rename_i s₁ e
      obtain ⟨⟨s₂, t₂⟩, h₂, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      exact (lds_mem n w l h₂).trans (ld_mem n w i e)

section
variable {g : Wide.Geo} {base : Addr} {n q : Nat}
open VG.Proof.Fe48.X86_64.Wide
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.Bignum.X86_64.Ifma (qv)

/-- Half 1's first `k` limbs are in slot `SB`. -/
structure Sh (g : Wide.Geo) (base : Addr) (n k : Nat) (s t : State) : Prop where
  eq : t = s.setMem t.mem
  mem : Unch base [(g.n + 32 * (n * 2), 32 * n)] s.mem t.mem
  val : ∀ i < k, ∀ j < 4, word t.mem base (g.n + 32 * (n * 2 + i) + 8 * j) = qv (view g base 1 s) (vreg i) j

theorem splitHi_ok (hg : g.Ok) {s : State} (hs : At g base s) (hl : 96 * n ≤ g.l) :
    WP isa (.block ((List.range n).map fun i => .e5ExtractStore (sl n g.n SB i) (v i) 1)) s (Sh g base n n s) := by
  have hn := hg.n
  have key : ∀ k ≤ n, WP isa (.block ((List.range k).map fun i => .e5ExtractStore (sl n g.n SB i) (v i) 1)) s (Sh g base n k s) := by
    intro k
    induction k with
    | zero => exact fun _ => WP.block_nil ⟨rfl, Unch.refl _ _ _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t I => ?_
      have tg : t.gpr = s.gpr := by rw [I.eq]; rfl
      have tw : t.wr = s.wr := by rw [I.eq]; rfl
      have ea (f : Nat) (u : State) (hu : u.gpr = s.gpr) : u.ea (sl n g.n f k) = off base (g.n + 32 * (n * f + k)) := by
        show u.ea (at_ .rdi _) = _
        rw [Fe48.X86_64.ea_at, hu, hs.scr.rdi, off, Nat.mul_add, ← Nat.mul_assoc]
      have iw : InRegions s.wr (off base (g.n + 32 * (n * 2 + k))) 32 := in_wr hs.scr (by omega) (by decide)
      refine st32 (i := .e5ExtractStore (sl n g.n SB k) (v k) 1) rfl (ea 2 t tg) (by rw [tw]; exact iw) (by omega) fun b be ub vb => WP.block_nil ?_
      refine ⟨by rw [be, I.eq]; rfl, ?_, fun i hi j hj => ?_⟩
      · exact (I.mem.trans ub).cover fun w hw => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> exact ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
      · by_cases e : i = k
        · subst e
          have e0 : t.vz (v i) 3 ++ t.vz (v i) 2 = (view g base 1 s).vy (v i) := by rw [I.eq, view_vy]; rfl
          exact (vb j hj).trans (congrArg _ e0)
        · exact (ub.word (by simp only [List.mem_singleton, forall_eq]; omega) (by omega)).trans (I.val i (by omega) j hj)
  exact key n (Nat.le_refl n)

/-- Half 1's registers, after the stores into slot `SB`. -/
theorem Sh.hd {m : Nat} [NeZero m] {s t : State} (S : Sh g base n n s t) (hs : s.gpr .rdi = base) (hn : n ≤ 32) (hq : 32 ≤ q ∧ g.n = 32 * (q - 32)) {k u : Nat} (hk : k < 4) {x : Fin m}
    (H : Hd 0 n (view g base 1 s) ⟨0, k, u⟩ x) : Hd 0 n t ⟨q + n * 2, k, u⟩ x := by
  have hd : t.gpr .rdi = base := by rw [S.eq]; exact hs
  have e : ∀ j < n, pl 0 t (q + n * 2 + j) k = pl 0 (view g base 1 s) (0 + j) k := fun j hj => by
    rw [pl_slot hd (by omega), pl_reg 0 _ (by omega), show 32 * (q + n * 2 + j - 32) = g.n + 32 * (n * 2 + j) by omega, Nat.zero_add]
    exact congrArg _ (S.val j hj k hk)
  refine ⟨fun j hj => by rw [e j hj]; exact H.bd j hj, ?_⟩
  rw [← H.val]
  exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

end

/-! ## The sum's run -/

/-- The first accumulator's elements, which the sum reads. -/
def K4 (n q : Nat) : List Ent := [⟨q + n, 0, 1⟩, ⟨q + n, 1, 1⟩, ⟨q + n, 2, 2⟩, ⟨q + n, 3, 4⟩]

/-- What the sum's code needs: `Wide.lean`'s `SumOk`, but the slot `SE` not read and the last blocks `uB4`. -/
structure SumOk4 (P : Par) (n q : Nat) (zs : List (Nat × Nat)) (g : Wide.Geo) : Prop where
  pz : P.zs = [(g.n, g.l)]
  nar : Wide.nar g ((List.range n).map fun i => ld true n g.w i SA i) = some ((List.range n).map fun i => ld false n g.n i SA i)
  ld : linChk P n (K4 n q) ldO ((List.range n).map fun i => Comb.ld false n g.n i SA i) = some ()
  le : LeK (outK (K4 n q) ldO (nn n)) [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 4⟩]
  a : Run P n n zs (uK n q) (Wide.uA n q g.n) (uM n q)
  b4 : Run P n n zs (uM n q ++ ([⟨n, 1, 1⟩] : List Ent)) (uB4 n q g.n) one4

/-- The sum's code after its first block. -/
def sumRk (n base d : Nat) (ml : List Instr) : Prog isa :=
  .seq (.block ml) (.seq (.block (sum1 n base)) (.seq (.block ml) (.seq (.block (rhoV n d ++ sum2k n base))
    (.seq (.block ml) (.seq (.block (sum3k n base)) (.seq (.block ml) (.seq (.block (sum4k n base)) (.block ml))))))))

theorem sumPk_eq {mul4 : Prog isa} {ml : List Instr} (hm : mul4.inline = .block ml) (n base d : Nat) :
    (HComb4.sumPk n base mul4 d).inline = .seq (.block (sum0 n base)) (sumRk n base d ml) := by unfold sumRk; rw [← hm]; rfl

section
variable {C : Curve} {P : Par} {n q : Nat} {zs : List (Nat × Nat)} {g : Wide.Geo} {sq ml mz : List Instr} {base : Addr}
open VG.Proof.Fe48.X86_64.Wide
open VG.Proof.Weierstrass.X86_64 VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Bignum.X86_64.Ifma (qv)

theorem part4_ok {m : Nat} [NeZero m] (H : WideOk P m n zs g q sq ml mz) (U : SumOk4 P n q zs g) (hn : n ≤ 32) {ρ : Fin m} {s : State} (r : Rd P g base s) {A : Nat → J3 m}
    (hH : ∀ h < 2, Holds 0 n (view g base h s) (K4 n q) (cX ρ (A h) 0 0 0 0)) :
    WP isa (.block (part2 n g.n g.w)) s fun t => (KeepRegs [] s t ∧ Unch base [(g.n, g.l)] s.mem t.mem) ∧ Holds 0 n t (uK n q) (uX ρ (A 0) (A 1)) := by
  have hg := H.ok
  have hl := H.l
  have hal := H.madd.al
  unfold part2
  rw [WP.block_append_iff]
  refine WP.mono (wp_and ((Sim.nar hg U.nar).run base s r.toAt (fun h t => Holds 0 n t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 4⟩] (cX ρ (A h) 0 0 0 0)) fun h hh => ?_)
    fun _ _ he => match he with | .block e => lds_mem n g.w _ e) fun a ⟨⟨fa, Ha⟩, am⟩ => ?_
  · refine WP.mono (lin_ok (x := cX ρ (A h) 0 0 0 0) (by rw [hal]; decide) (r.ctxV H h) (by rw [hal]; exact hH h hh) U.ld) fun t ⟨_, ht⟩ => ?_
    rw [hal] at ht
    refine holds_le ht U.le fun i hi => ?_
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact one_term _ _
  · refine WP.mono (split_ok hg (fa.at r.toAt) (by omega)) fun t S => ⟨⟨?_, ?_⟩, fun i hi => ?_⟩
    · exact fa.keep.trans (by rw [S.eq]; exact ⟨fun _ _ => rfl, rfl, rfl⟩)
    · rw [← am]; exact S.mem
    · have hi : i < 8 := hi
      have hd := fa.gpr ▸ r.scr.rdi
      have S0 := fun k (hk : k < 4) u x => S.hd (m := m) hd hn H.q (h := 0) (k := k) (u := u) (x := x) (by decide) hk
      have S1 := fun k (hk : k < 4) u x => S.hd (m := m) hd hn H.q (h := 1) (k := k) (u := u) (x := x) (by decide) hk
      rw [Nat.add_zero, Nat.mul_one] at S0
      rw [show n * (1 + 1) = 2 * n by omega] at S1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact S0 0 (by decide) _ _ (Ha 0 (by decide) 0 (show 0 < 4 by decide))
      · exact S0 1 (by decide) _ _ (Ha 0 (by decide) 1 (show 1 < 4 by decide))
      · exact S0 2 (by decide) _ _ (Ha 0 (by decide) 2 (show 2 < 4 by decide))
      · exact S0 3 (by decide) _ _ (Ha 0 (by decide) 3 (show 3 < 4 by decide))
      · exact S1 0 (by decide) _ _ (Ha 1 (by decide) 0 (show 0 < 4 by decide))
      · exact S1 1 (by decide) _ _ (Ha 1 (by decide) 1 (show 1 < 4 by decide))
      · exact S1 2 (by decide) _ _ (Ha 1 (by decide) 2 (show 2 < 4 by decide))
      · exact S1 3 (by decide) _ _ (Ha 1 (by decide) 3 (show 3 < 4 by decide))


theorem sumT4_ok {m : Nat} [NeZero m] (H : WideOk P m n zs g q sq ml mz) (U : SumOk4 P n q zs g) (hn : 2 * n ≤ 32) {mul4 : Prog isa} (hm : mul4.inline = .block ml) {ρ : Fin m} {L : Nat → Nat} (hL : RhoL m n ρ L) {d : Nat}
    (hd : d + 8 * n ≤ 8192) (hd1 : d + 8 * n ≤ g.n ∨ g.n + g.l ≤ d) (hd2 : d + 8 * n ≤ g.w ∨ g.w + 2 * g.l ≤ d)
    {s : State} (r : Rd P g base s) (hr : RhoM n d L base s.mem) {A B : J3 m} (Ha : Holds 0 n s (uK n q) (uX 1 A B)) :
    WP isa (HComb4.sumPk n g.n mul4 d).inline s fun t => (KeepRegs [] s t ∧ Unch base [(g.w, 2 * g.l), (g.n, g.l)] s.mem t.mem) ∧ Holds 0 n t one4 (sXk ρ (A.add B)) := by
  have hg := H.ok
  have hal := H.madd.al
  have h0 : P.al < 32 := by rw [hal]; decide
  have hkn := hg.kn
  have hkw := hg.kw
  have hk := hg.k
  have rd {t : State} (k : KeepRegs [] s t) (hU : Unch base [(g.w, 2 * g.l), (g.n, g.l)] s.mem t.mem) : Rd P g base t :=
    ⟨⟨r.scr.of_keepRegs k (by decide), (k.gpr _ (by decide)).trans r.r10⟩, fun i hi => by rw [hU.word (by simp; omega) (by omega)]; exact r.k i hi⟩
  have vs {u v : State} (hu : u.gpr .rdi = base) (w : Vs P u v) : KeepRegs [] u v ∧ Unch base [(g.w, 2 * g.l), (g.n, g.l)] u.mem v.mem := by
    have := w.mem; rw [hu, U.pz] at this
    exact ⟨⟨fun _ _ => by rw [w.gpr], w.rd, w.wr⟩, this.mono (by simp)⟩
  have tr {u v w : Mem} (a : Unch base [(g.w, 2 * g.l), (g.n, g.l)] u v) (b : Unch base [(g.w, 2 * g.l), (g.n, g.l)] v w) : Unch base [(g.w, 2 * g.l), (g.n, g.l)] u w := (a.trans b).mono (by simp)
  rw [sumPk_eq hm]
  refine WP.seq ?_
  have h1 := run_ok H.madd.fld h0 U.a (r.ctx0 H) (by rw [hal]; exact Ha) (y := seqX (uX 1 A B) (uA n q g.n)) (fun _ _ => rfl)
  rw [hal] at h1
  refine WP.mono (WP.seq_iff.1 h1) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono h fun b ⟨vb, _, Hb⟩ => WP.seq ?_)))
  obtain ⟨kb, Ub⟩ := vs r.scr.rdi vb
  have rb := rd kb Ub
  rw [WP.block_append_iff]
  refine WP.mono (rhoV_ok rb.scr hn hd hL (fun i hi => by rw [Ub.word (by simp; omega) (by omega)]; exact hr i hi) (by have := H.q; simp [uM, one4]; omega) Hb) fun c ⟨⟨cg, cm, cd, cw⟩, Hc, Hρ⟩ => ?_
  have kbc : KeepRegs [] b c := ⟨fun _ _ => by rw [cg], cd, cw⟩
  have ksc := kb.trans kbc
  have Usc : Unch base [(g.w, 2 * g.l), (g.n, g.l)] s.mem c.mem := by rw [cm]; exact Ub
  have rc := rd ksc Usc
  have Hc' := Holds.mk Hc (K' := [⟨n, 1, 1⟩]) (y := fun _ => ρ) fun i hi => by
    have : i = 0 := Nat.lt_one_iff.1 hi
    subst this; exact Hρ 1 (by decide)
  have h2 := run_ok H.madd.fld h0 U.b4 (rc.ctx0 H) (by rw [hal]; exact Hc') (fun _ _ => rfl)
  rw [hal] at h2
  refine WP.mono (WP.seq_iff.1 h2) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h =>
    WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.mono h fun t ⟨vt, _, Ht⟩ => ?_))))
  obtain ⟨kt, Ut⟩ := vs rc.scr.rdi vt
  refine ⟨⟨ksc.trans kt, tr Usc Ut⟩, fun i hi => ?_⟩
  have hi : i < 4 := hi
  rw [← sumX4 n q g.n ρ A B ?_ ?_ i hi]
  · exact Ht i hi
  · exact fun j hj => ite_eq_left hj
  · rfl


theorem part2b_ok {m : Nat} [NeZero m] (H : WideOk P m n zs g q sq ml mz) (U : SumOk4 P n q zs g) (hn : n ≤ 32) {ρ : Fin m} {s : State} (r : Rd P g base s) {A : Nat → J3 m}
    (hH : ∀ h < 2, Holds 0 n (view g base h s) (K4 n q) (cX ρ (A h) 0 0 0 0)) :
    WP isa (.block (HComb4.part2b n g.n g.w)) s fun t => (KeepRegs [] s t ∧ Unch base [(g.w, 2 * g.l), (g.n + 32 * (n * 2), 32 * n)] s.mem t.mem) ∧
      ∀ i < 4, Hd 0 n t ((uK n q).getD (4 + i) .zero) (uX ρ (A 0) (A 1) (4 + i)) := by
  have hg := H.ok
  have hl := H.l
  have hal := H.madd.al
  unfold HComb4.part2b
  rw [WP.block_append_iff]
  refine WP.mono ((Sim.nar hg U.nar).run base s r.toAt (fun h t => Holds 0 n t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 4⟩] (cX ρ (A h) 0 0 0 0)) fun h hh => ?_) fun a ⟨fa, Ha⟩ => ?_
  · refine WP.mono (lin_ok (x := cX ρ (A h) 0 0 0 0) (by rw [hal]; decide) (r.ctxV H h) (by rw [hal]; exact hH h hh) U.ld) fun t ⟨_, ht⟩ => ?_
    rw [hal] at ht
    refine holds_le ht U.le fun i hi => ?_
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact one_term _ _
  · refine WP.mono (splitHi_ok hg (fa.at r.toAt) (by omega)) fun t S => ⟨⟨?_, fa.mem.trans S.mem⟩, fun i hi => ?_⟩
    · exact fa.keep.trans (by rw [S.eq]; exact ⟨fun _ _ => rfl, rfl, rfl⟩)
    · have hd := fa.gpr ▸ r.scr.rdi
      have S1 := fun k (hk : k < 4) u x => S.hd (m := m) hd hn H.q (k := k) (u := u) (x := x) hk
      rw [show n * 2 = 2 * n by omega] at S1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact S1 0 (by decide) _ _ (Ha 1 (by decide) 0 (show 0 < 4 by decide))
      · exact S1 1 (by decide) _ _ (Ha 1 (by decide) 1 (show 1 < 4 by decide))
      · exact S1 2 (by decide) _ _ (Ha 1 (by decide) 2 (show 2 < 4 by decide))
      · exact S1 3 (by decide) _ _ (Ha 1 (by decide) 3 (show 3 < 4 by decide))

end

theorem sokS : SumOk4 par0 8 102 [(3264, 32)] geoS where
  pz := rfl
  nar := narS
  ld := by decide +kernel
  le := by decide
  a := P384.Comb.sok.a
  b4 := runB4

end VG.Proof.Fe48.X86_64.P384.Sum4
