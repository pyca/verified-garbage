module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombH
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.Weierstrass.JacIP
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.RangeCover
import VerifiedGarbage.Proof.Mont.PPC64LE.Row

/-!
# Hamburg's signed comb with incomplete additions, on PPC64LE

`combB` (`Impl/Weierstrass/PPC64LE/TCombH.lean`): each round's combs from
the first up (`r31 = c`), into two Jacobian accumulators, `A` in the point
functions' `P` for every comb but the top one of its round, and `T` in
their `O` for the top combs (`BInv`). Each comb but the first of each is
added in place by the incomplete mixed addition (`jmaddP_ok`, `jmaddO_ok`:
`InvJ.madd`, which `hamb_acc_ne` and `hamb_top_ne` show exact there), both
are doubled in place between rounds (`dblB_ok`), and at the end both go to
homogeneous coordinates in place and one complete addition sums them
(`sumB_ok`), so that `combB_ok` ends as `combH_ok` does: `R = [hHi 0]P`.
The in-place point functions write `P` or `O` directly (`OpsOkW`,
`fnOpsW_ok`).
-/

-- separate module: the comb with incomplete additions, which only the
-- signatures' generator (`Proof/Ecdsa/PPC64LE/HComb.lean`) uses.

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombA

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH
open VG.Impl.Weierstrass.Point (elemBytes ownAt aAt b3At oAt pAt qAt)
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass

/-! ## Point functions in place -/

/-- The slots an in-place point function writes: `O`, `P` and the
temporaries. -/
def wIdsW : List Nat := [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 16]

/-- The slots it reads first: `O`, `P`, `Q`, `a` and `3b`. -/
def rIdsW : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- A formula on the function's slots that writes only `wIdsW` and reads only
`R` (`P`, `Q`, `a`, `3b`, and maybe `O`) or what it wrote. -/
structure OpsOkW (R : List Nat) (ops : List FOp) : Prop where
  slots : ∀ op ∈ ops, op.out ∈ wIdsW ∧ ∀ x ∈ op.out :: op.ins, x < 17
  reads : readsOk ops R = true
  sub : ∀ x ∈ R, x ∈ rIdsW
  has : ∀ x ∈ rIds, x ∈ R

theorem rIdsW_lt : ∀ x ∈ rIdsW, x < 17 := by decide

theorem enc_rIdsW {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) : ∀ x ∈ rIdsW, enc k false x + 8 * k ≤ ownAt k := by
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega_using [hk3, hk6]
  all_goals decide

theorem enc_layW {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) : LayR k 17 wIdsW (enc k false) := by
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega_using [hk3, hk6]
  all_goals exact ⟨by decide, by decide⟩

theorem enc_wIdsW {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    ∀ w ∈ wIdsW, (enc k false w + 8 * k ≤ ownAt k ∨ ownAt k + 8 ≤ enc k false w) ∧
      ((oAt k ≤ enc k false w ∧ enc k false w + 8 * k ≤ qAt k) ∨
        (ownAt k ≤ enc k false w ∧ enc k false w + 8 * k ≤ 4096)) := by
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega_using [hk3, hk6]
  all_goals decide

theorem progs_noFrames : ∀ ps : List (Prog isa), (∀ p ∈ ps, p.noFrames = true) → (progs ps).noFrames = true
  | [], _ => rfl
  | [p], h => h p (List.mem_singleton_self _)
  | p :: q :: ps, h => by
    show (p.noFrames && (progs (q :: ps)).noFrames) = true
    rw [h p List.mem_cons_self, progs_noFrames (q :: ps) fun r hr => h r (List.mem_cons_of_mem _ hr)]
    rfl

/-- A point function made of field operations has no frames. -/
theorem fnOps_noFrames (S : Impl.Weierstrass.Mont.Modulus) (ops : List FOp) :
    (Point.fnOps S false ops).noFrames = true := by
  show ((Code.block _).noFrames && ((fprogR (enc S.k false) S ops).noFrames && (Code.block _).noFrames)) = true
  rw [fprogR, progs_noFrames _ fun p hp => ?_]
  · rfl
  obtain ⟨op, -, rfl⟩ := List.mem_map.mp hp
  cases op <;> rfl

/-- An in-place point function: `fnOps_ok` for formulas that also write `P`
and may read `O` (`OpsOkW`): the memory changed only at `O`, `P` and the own
working space, and there only at the slots `ops` writes, which hold what
`ops` computes. -/
theorem fnOpsW_ok {S : Impl.Weierstrass.Mont.Modulus} [NeZero S.m] (hM : ModOk S.k S.m) (hodd : S.m % 2 = 1)
    {R : List Nat} {ops : List FOp} (hO : OpsOkW R ops) {s : State} (hp : PrePt S.k S.m false s)
    (hlt : ∀ x ∈ R, wordsVal s.mem (s.gpr .r3) (enc S.k false x) S.k < S.m) :
    WP isa (Point.fnOps S false ops) s fun s' => abiPreserved s s' ∧ (∀ r, r ∉ fnClob → s'.gpr r = s.gpr r) ∧
      Outs (s.gpr .r3) [(oAt S.k, 6 * elemBytes S.k), (ownAt S.k, 4096 - ownAt S.k)] s.mem s'.mem ∧
      (∀ x, x + 8 * S.k ≤ ownAt S.k →
        (∀ op ∈ ops, enc S.k false op.out + 8 * S.k ≤ x ∨ x + 8 * S.k ≤ enc S.k false op.out) →
        wordsVal s'.mem (s.gpr .r3) x S.k = wordsVal s.mem (s.gpr .r3) x S.k) ∧
      ∀ j < 6, j ∈ validAfter ops R →
        wordsVal s'.mem (s.gpr .r3) (enc S.k false j) S.k < S.m ∧
        toM S.m (2 ^ (64 * S.k)) (wordsVal s'.mem (s.gpr .r3) (enc S.k false j) S.k) =
          runOps ops (E₀ S.k S.m false s) j := by
  have hl := lay_nums hp.k3 hp.k6
  have hR := enc_rIdsW hp.k3 hp.k6
  have hW := enc_wIdsW hp.k3 hp.k6
  have hfit := hp.fit
  have hs : Ws s (s.gpr .r3) 4096 := ⟨⟨8192, by decide, by rw [hp.wr]; simp, hfit⟩, by decide⟩
  have h3 : At s (s.gpr .r3) .r3 0 := by simp [At, off]
  rw [Point.fnOps]
  -- The entry: `lr` saved.
  have hent : WP isa (.block (entry S.k)) s fun s₁ => Kp fnClob s s₁ ∧
      s₁.mem = s.mem.writeW (off (s.gpr .r3) (saveAt S.k)) s.lr := by
    refine wp_step exec_mflr (wp_step (std_ok (hs.write _ _) (h3.write _) (by decide) (d := saveAt S.k)
      (by simp only [saveAt]; omega_using [hl]) (by simp only [saveAt]; omega_using [hl])) (WP.block_nil ?_))
    simp only [write_gpr, ite_true, Nat.zero_add]
    exact ⟨(Kp.write s _ (by decide)).trans (Kp.store _ _ _), rfl⟩
  refine WP.seq (WP.mono hent fun s₁ ⟨K₁, m₁⟩ => ?_)
  have O₁ := writeW_outside s.mem (s.gpr .r3) (d := saveAt S.k) s.lr (by simp only [saveAt]; omega_using [hl])
  rw [← m₁] at O₁
  have hI : InvR S.k 17 (enc S.k false) (s.gpr .r3) S.m R (E₀ S.k S.m false s) s₁ := by
    have heq : ∀ x ∈ R, wordsVal s₁.mem (s.gpr .r3) (enc S.k false x) S.k =
        wordsVal s.mem (s.gpr .r3) (enc S.k false x) S.k := fun x hx =>
      O₁.wordsVal (by have := hR x (hO.sub x hx); simp only [saveAt]; omega_using [this])
        (by have := hR x (hO.sub x hx); omega_using [hl, this])
    exact ⟨⟨by rw [K₁.g], by rw [K₁.wr, hp.wr]; simp, hfit⟩, fun x hx => rIdsW_lt x (hO.sub x hx),
      fun x hx => by rw [heq x hx]; exact hlt x hx, fun x hx => by rw [heq x hx]; rfl⟩
  refine WP.seq (WP.mono (fprogR_ok hM rfl (enc_layW hp.k3 hp.k6) (unitMod_pow_two hodd _) ops hI hO.slots
    hO.reads) fun s₂ ⟨K₀, I₂⟩ => ?_)
  obtain K : KeepR S.k (enc S.k false) (s.gpr .r3) wIdsW s₁ s₂ := K₀.mono fun w hw => by
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    exact (hO.slots op hop).1
  -- The restore.
  have hs₂ : Ws s₂ (s.gpr .r3) 4096 := ⟨⟨8192, by decide, by rw [K.wr, K₁.wr, hp.wr]; simp, hfit⟩, by decide⟩
  have h3₂ : At s₂ (s.gpr .r3) .r3 0 := by rw [At, K.gpr _ (by decide), K₁.g]; exact h3
  have hsv : word s₂.mem (s.gpr .r3) (saveAt S.k) = s.lr := by
    rw [Outs.word K.mem (fun r hr => ?_) (by simp only [saveAt]; omega_using [hl]), m₁, word_writeW_self]
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hr
    rcases hr with ⟨x, hx, rfl⟩ | rfl
    · rcases (hW x hx).1 with h | h <;> [exact .inr (by simp only [saveAt]; omega_using [h]);
        exact .inl (by simp only [saveAt]; omega_using [h])]
    · exact .inl (by simp only [saveAt]; omega_using [hl])
  refine wp_step (ld_ok hs₂ h3₂ (by decide) (by simp only [saveAt]; omega_using [hl]) (d := saveAt S.k)
    (by simp only [saveAt]; omega_using [hl])) (wp_step exec_mtlr (WP.block_nil ?_))
  simp only [write_gpr, ite_true, Nat.zero_add, hsv]
  refine ⟨⟨fun r hr => ?_, ?_, rfl⟩, fun r hr => ?_, ?_, fun x hx hap => ?_, fun j hj hv => ?_⟩
  · have hr' : r ∉ fnClob := fun h => absurd h ((by decide : ∀ r ∈ preserved, r ∉ fnClob) r hr)
    have : r ≠ .r0 := fun h => hr' (h ▸ by decide)
    simp only [write_gpr, this, ite_false]
    rw [K.gpr r hr', K₁.gpr r hr']
  · simp only [write_sp]; rw [K.sp, K₁.sp]
  · have : r ≠ .r0 := fun h => hr (h ▸ by decide)
    simp only [this, ite_false]
    rw [K.gpr r hr, K₁.gpr r hr]
  · simp only [write_mem]
    refine (Outs.cover (rs := [(saveAt S.k, 8)]) ?_ fun r hr => ?_).trans (Outs.cover K.mem fun r hr => ?_)
    · rw [m₁]; exact Outs.of_outside (writeW_outside s.mem _ s.lr (by simp only [saveAt]; omega_using [hl]))
        (List.mem_singleton_self _)
    · rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [saveAt]; omega_using [],
        by simp only [saveAt]; omega_using [hl]⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hr
      rcases hr with ⟨x, hx, rfl⟩ | rfl
      · rcases (hW x hx).2 with h | h
        · exact ⟨_, List.mem_cons_self, h.1, by dsimp only; omega_using [hl, h]⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.1, by dsimp only; omega_using [h]⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by dsimp only; omega_using [hl],
          by dsimp only; omega_using [hl]⟩
  · simp only [write_mem]
    obtain e₂ : wordsVal s₂.mem (s.gpr .r3) x S.k = wordsVal s₁.mem (s.gpr .r3) x S.k := by
      refine Unch.wordsVal K₀.mem (fun r hr => ?_) (by omega_using [hl, hx])
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hr
      rcases hr with ⟨w, ⟨op, hop, rfl⟩, rfl⟩ | rfl
      · exact (hap op hop).symm
      · exact .inl (by dsimp only; omega_using [hl, hx])
    rw [e₂]
    exact O₁.wordsVal (.inl (by simp only [saveAt]; omega_using [hx])) (by omega_using [hl, hx])
  · simp only [write_mem]; exact ⟨I₂.lt j hv, I₂.val j hv⟩

/-- A call of the in-place point function made of `ops` (`OpsOkW`), from the
working space at `r3`: `formCall_ok` for formulas writing `O` and `P`. -/
theorem opsCallW_ok {S : Impl.Weierstrass.Mont.Modulus} {m k : Nat} [NeZero m] (hm : S.m = m) (hk : S.k = k)
    (hM : ModOk k m) (hodd : m % 2 = 1) (hk3 : 3 ≤ k) (hk6 : k ≤ 6) (nm : String) {ops : List FOp}
    {R : List Nat} (hO : OpsOkW R ops) {s : State} {base : Addr} (hw : WsReg s base)
    (hlt : ∀ x ∈ R, wordsVal s.mem base (enc k false x) k < m) :
    WP isa (opsCall S nm ops) s fun s' => Rk fnClob s s' ∧
      Outs base [(oAt k, 6 * elemBytes k), (ownAt k, 4096 - ownAt k)] s.mem s'.mem ∧
      (∀ x, x + 8 * k ≤ ownAt k →
        (∀ op ∈ ops, enc k false op.out + 8 * k ≤ x ∨ x + 8 * k ≤ enc k false op.out) →
        wordsVal s'.mem base x k = wordsVal s.mem base x k) ∧
      ∀ j < 6, j ∈ validAfter ops R → wordsVal s'.mem base (enc k false j) k < m ∧
        Eb k m false s'.mem base j = runOps ops (Eb k m false s.mem base) j := by
  obtain ⟨c, w, m', k', d⟩ := S
  dsimp only at hm hk
  subst hm hk
  have hcov : Covers [⟨base, 8192⟩] s.wr := Covers.of_mem fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; exact hw.wr
  have g3 : ∀ t : State, (t.callEntry.withRegions [] [⟨base, 8192⟩]).gpr .r3 = t.gpr .r3 := fun t => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide)]
  rw [opsCall]
  refine WP.call (k := ⟨fun t => PrePt k' m' false t ∧
        (∀ x ∈ R, wordsVal t.mem (t.gpr .r3) (enc k' false x) k' < m') ∧ t.gpr .r3 = base ∧ t.mem = s.mem,
      fun t t' => (∀ r, r ∉ fnClob → t'.gpr r = t.gpr r) ∧
        Outs (t.gpr .r3) [(oAt k', 6 * elemBytes k'), (ownAt k', 4096 - ownAt k')] t.mem t'.mem ∧
        (∀ x, x + 8 * k' ≤ ownAt k' →
          (∀ op ∈ ops, enc k' false op.out + 8 * k' ≤ x ∨ x + 8 * k' ≤ enc k' false op.out) →
          wordsVal t'.mem (t.gpr .r3) x k' = wordsVal t.mem (t.gpr .r3) x k') ∧
        ∀ j < 6, j ∈ validAfter ops R → wordsVal t'.mem (t.gpr .r3) (enc k' false j) k' < m' ∧
          toM m' (2 ^ (64 * k')) (wordsVal t'.mem (t.gpr .r3) (enc k' false j) k') =
            runOps ops (Eb k' m' false t.mem (t.gpr .r3)) j,
      fun _ _ => True, none⟩)
    (fun t ⟨hp, hl, _, _⟩ => by
      obtain ⟨tr, t', he, A, G, O, Kp, L⟩ := fnOpsW_ok (S := ⟨c, w, m', k', d⟩) hM hodd hO hp hl
      exact ⟨tr, t', he, A, G, O, Kp, L⟩)
    (rd := []) (wr := [⟨base, 8192⟩])
    ⟨⟨by rw [State.withRegions_wr, g3, hw.r3], by rw [g3, hw.r3]; exact hw.nowrap, hk3, hk6,
        fun x hx => by
          rw [g3, hw.r3, State.withRegions_mem, State.callEntry_mem]
          exact hlt x (hO.has x hx)⟩,
      fun x hx => by
        rw [g3, hw.r3, State.withRegions_mem, State.callEntry_mem]
        exact hlt x hx,
      by rw [g3, hw.r3],
      by rw [State.withRegions_mem, State.callEntry_mem]⟩
    (Covers.right hcov) hcov ?_ (fnOps_noFrames _ _)
  intro s' r' w' p' _ _ _ ⟨G, O, Kp, L⟩
  simp only [State.withRegions_mem, State.callEntry_mem, g3, hw.r3, State.withRegions_gpr] at G O Kp L
  refine ⟨⟨fun r hr => ?_, r', w', p'⟩, O, Kp, fun j hj hv => ⟨(L j hj hv).1, (L j hj hv).2⟩⟩
  have hl : r ∉ linkRegs := not_mem_sub hr
  rw [G r hr, State.callEntry_gpr _ hl]

/-! ## The points' slots -/

/-- The points the comb moves between: `R`, and the point functions' `O`,
`P` and `Q`. -/
inductive Sl where
  | r | o | p | q

/-- A point's slots. -/
def Sl.pt (K : TCombCfg) : Sl → Pt
  | .r => K.L.R
  | .o => K.O
  | .p => K.P
  | .q => K.Q

def Sl.idx : Sl → Nat
  | .r => 0
  | .o => 1
  | .p => 2
  | .q => 3

theorem Sl.ne {a b : Sl} (h : a.idx ≠ b.idx := by decide) : a ≠ b := fun e => h (congrArg Sl.idx e)

/-- The point `b` holds after `o = a`. -/
def Sl.upd (o₀ a₀ : Sl) : Sl → Sl
  | .r => match o₀ with | .r => a₀ | _ => .r
  | .o => match o₀ with | .o => a₀ | _ => .o
  | .p => match o₀ with | .p => a₀ | _ => .p
  | .q => match o₀ with | .q => a₀ | _ => .q

theorem Sl.upd_cases (o₀ a₀ b : Sl) : (b = o₀ ∧ Sl.upd o₀ a₀ b = a₀) ∨ (b ≠ o₀ ∧ Sl.upd o₀ a₀ b = b) := by
  cases o₀ <;> cases b <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨Sl.ne, rfl⟩

/-- A point's three words. -/
def PV (K : TCombCfg) (m : Mem) (base : Addr) (p : Pt) : Nat × Nat × Nat :=
  (wordsVal m base p.x K.L.M.n, wordsVal m base p.y K.L.M.n, wordsVal m base p.z K.L.M.n)

/-- A point's words below `p`. -/
def PLt (K : TCombCfg) (C : Curve) (base : Addr) (m : Mem) (p : Pt) : Prop :=
  ∀ x ∈ [p.x, p.y, p.z], wordsVal m base x K.L.M.n < C.p

/-- A point holds a Jacobian triple of `A`. -/
def JAt (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (p : Pt) (A : Point C) : Prop :=
  PLt K C base s.mem p ∧
    InvJ C (tmv C K.L.M.n base s p.x) (tmv C K.L.M.n base s p.y) (tmv C K.L.M.n base s p.z) A

/-- A point holds a homogeneous triple of `A`. -/
def HAt (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (p : Pt) (A : Point C) : Prop :=
  PLt K C base s.mem p ∧
    Rep C (tmv C K.L.M.n base s p.x) (tmv C K.L.M.n base s p.y) (tmv C K.L.M.n base s p.z) A

/-- `Q` holds an affine triple: `Z = 1`. -/
def QOk (K : TCombCfg) (C : Curve) (base : Addr) (s : State) : Prop :=
  PLt K C base s.mem K.Q ∧ tmv C K.L.M.n base s K.Q.z = 1

/-- `Q` holds the entry `E`, affine. -/
def QAt (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (E : Point C) : Prop :=
  QOk K C base s ∧ HAt K C base s K.Q E

section
variable {K : TCombCfg} {C : Curve} {base : Addr}

theorem PV.of_words {m m' : Mem} {p : Pt}
    (h : ∀ x ∈ [p.x, p.y, p.z], wordsVal m' base x K.L.M.n = wordsVal m base x K.L.M.n) :
    PV K m' base p = PV K m base p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  simp only [PV]; rw [h.1, h.2.1, h.2.2]

theorem PLt.congr {m m' : Mem} {p p' : Pt} (e : PV K m' base p = PV K m base p') (h : PLt K C base m p') :
    PLt K C base m' p := by
  simp only [PV, Prod.mk.injEq] at e
  obtain ⟨ex, ey, ez⟩ := e
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h ⊢
  rw [ex, ey, ez]; exact h

theorem JAt.congr {s t : State} {p p' : Pt} {A : Point C} (e : PV K t.mem base p = PV K s.mem base p')
    (h : JAt K C base s p' A) : JAt K C base t p A := by
  refine ⟨h.1.congr e, ?_⟩
  simp only [PV, Prod.mk.injEq] at e
  obtain ⟨ex, ey, ez⟩ := e
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) A
  rw [ex, ey, ez]; exact h.2

theorem HAt.congr {s t : State} {p p' : Pt} {A : Point C} (e : PV K t.mem base p = PV K s.mem base p')
    (h : HAt K C base s p' A) : HAt K C base t p A := by
  refine ⟨h.1.congr e, ?_⟩
  simp only [PV, Prod.mk.injEq] at e
  obtain ⟨ex, ey, ez⟩ := e
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) A
  rw [ex, ey, ez]; exact h.2

theorem QOk.congr {s t : State} (e : PV K t.mem base K.Q = PV K s.mem base K.Q) (h : QOk K C base s) :
    QOk K C base t := by
  refine ⟨h.1.congr e, ?_⟩
  simp only [PV, Prod.mk.injEq] at e
  show toM _ _ _ = 1
  rw [e.2.2]; exact h.2

theorem QAt.congr {s t : State} {E : Point C} (e : PV K t.mem base K.Q = PV K s.mem base K.Q)
    (h : QAt K C base s E) : QAt K C base t E :=
  ⟨h.1.congr e, h.2.congr e⟩

/-- A homogeneous triple with `Z = 1` is a Jacobian one. -/
theorem QAt.jat {s : State} {E : Point C} (h : QAt K C base s E) : JAt K C base s K.Q E :=
  ⟨h.1.1, InvJ.of_rep01 h.2.2 (.inl h.1.2)⟩

theorem sl_geom (h : Layout K) (a b : Sl) :
    (∀ d ∈ [(a.pt K).x, (a.pt K).y, (a.pt K).z], d + 8 * K.L.M.n ≤ 4096 ∧ d % 4 = 0) ∧
    (((a.pt K).x + 8 * K.L.M.n ≤ (a.pt K).y ∨ (a.pt K).y + 8 * K.L.M.n ≤ (a.pt K).x) ∧
      ((a.pt K).x + 8 * K.L.M.n ≤ (a.pt K).z ∨ (a.pt K).z + 8 * K.L.M.n ≤ (a.pt K).x) ∧
      ((a.pt K).y + 8 * K.L.M.n ≤ (a.pt K).z ∨ (a.pt K).z + 8 * K.L.M.n ≤ (a.pt K).y)) ∧
    (a ≠ b → ∀ d ∈ [(a.pt K).x, (a.pt K).y, (a.pt K).z], ∀ e ∈ [(b.pt K).x, (b.pt K).y, (b.pt K).z],
      d + 8 * K.L.M.n ≤ e ∨ e + 8 * K.L.M.n ≤ d) := by
  obtain ⟨h1, h2, he, hb3, ha, hq, hp, ho, -, -⟩ := lay_nums h.point.k3 h.point.k6
  obtain ⟨hqx, -, -, -, -, -, -, -, hq4⟩ := q_lay h
  have low := h.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨rx, ry, rz, -, -⟩ := low
  obtain ⟨-, -, -, -, -, rxl, ryl, rzl⟩ := h.point.al
  obtain ap := h.point.rne
  rw [Q_eq h] at hqx hq4
  simp only [elemBytes] at he hb3 ha hq hp ho h1 hqx
  refine ⟨?_, ?_, fun hab => ?_⟩
  · cases a <;> simp only [Sl.pt, TCombCfg.O, TCombCfg.P, Q_eq h, ptAt, elemBytes, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      omega_using [h1, h2, he, hb3, ha, hq, hp, ho, rx, ry, rz, rxl, ryl, rzl, hqx, hq4]
  · cases a
    · exact ap
    all_goals (simp only [Sl.pt, TCombCfg.O, TCombCfg.P, Q_eq h, ptAt, elemBytes]; omega_using [])
  · cases a <;> cases b <;> first
      | exact absurd rfl hab
      | (simp only [Sl.pt, TCombCfg.O, TCombCfg.P, Q_eq h, ptAt, elemBytes, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq] <;> omega_using [hq, hp, ho, rx, ry, rz])

/-- The ranges of a point lie in `loopWrites`. -/
theorem sl_cover (h : Layout K) (a : Sl) :
    ∀ w ∈ [((a.pt K).x, 8 * K.L.M.n), ((a.pt K).y, 8 * K.L.M.n), ((a.pt K).z, 8 * K.L.M.n)],
      ∃ w' ∈ loopWrites K, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  obtain ⟨-, -, -, -, -, hq, hp, ho, -, -⟩ := lay_nums h.point.k3 h.point.k6
  simp only [elemBytes] at hq hp ho
  intro w hw
  cases a
  · simp only [Sl.pt, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact ⟨w, by rcases hw with rfl | rfl | rfl <;> simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩
  all_goals
    refine ⟨(oAt K.L.M.n, 72 * K.L.M.n), by simp [loopWrites], ?_⟩
    simp only [Sl.pt, TCombCfg.O, TCombCfg.P, Q_eq h, ptAt, elemBytes, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega_using [hq, hp, ho]

/-- What the point functions write lies in `loopWrites`. -/
theorem outs_lw {m m' : Mem} (ot : Outs base [(oAt K.L.M.n, 6 * elemBytes K.L.M.n),
      (ownAt K.L.M.n, 4096 - ownAt K.L.M.n)] m m') :
    Unch base (loopWrites K) m m' := by
  refine (show Unch base _ m m' from ot).cover fun w hw => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨(oAt K.L.M.n, 72 * K.L.M.n), by simp [loopWrites], Nat.le_refl _,
      by simp only [elemBytes]; omega_using []⟩
  · exact ⟨_, by simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩

theorem outs3_lw {m m' : Mem} (ot : Outs base [(oAt K.L.M.n, 3 * elemBytes K.L.M.n),
      (ownAt K.L.M.n, 4096 - ownAt K.L.M.n)] m m') :
    Unch base (loopWrites K) m m' := by
  refine (show Unch base _ m m' from ot).cover fun w hw => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨(oAt K.L.M.n, 72 * K.L.M.n), by simp [loopWrites], Nat.le_refl _,
      by simp only [elemBytes]; omega_using []⟩
  · exact ⟨_, by simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩

theorem unch_lw {m₁ m₂ m₃ : Mem} (h₁ : Unch base (loopWrites K) m₁ m₂) (h₂ : Unch base (loopWrites K) m₂ m₃) :
    Unch base (loopWrites K) m₁ m₃ :=
  (h₁.trans h₂).cover fun w hw => ⟨w, by simpa only [List.mem_append, or_self] using hw, Nat.le_refl _,
    Nat.le_refl _⟩

/-- `o = a`, for two of the four points. -/
theorem copy4_ok (h : Layout K) {s : State} (hw : WsReg s base) (o₀ a₀ : Sl) (hoa : o₀.idx ≠ a₀.idx := by decide) :
    WP isa (.block (copyPt K.L.M.n (o₀.pt K) (a₀.pt K))) s fun t =>
      Kp [.r4] s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      ∀ b : Sl, PV K t.mem base (b.pt K) = PV K s.mem base ((Sl.upd o₀ a₀ b).pt K) := by
  have nw := hw.nowrap
  obtain ⟨io, oo, oa⟩ := sl_geom h o₀ a₀
  obtain ⟨ia, -, -⟩ := sl_geom h a₀ o₀
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at io ia
  refine WP.mono (copyPt_ok hw.ws hw.at3 (n := K.L.M.n) ?_ ?_ oo (oa (Sl.ne hoa)))
    fun t ⟨tx, ty, tz, kt, ot⟩ => ⟨kt, (show Unch base _ s.mem t.mem from ot).cover (sl_cover h o₀), fun b => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨io.1.2, io.2.1.2, io.2.2.2, ia.1.2, ia.2.1.2, ia.2.2.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega_using [io.1.1, io.2.1.1, io.2.2.1, ia.1.1, ia.2.1.1, ia.2.2.1]
  rcases Sl.upd_cases o₀ a₀ b with ⟨rfl, e⟩ | ⟨hb, e⟩
  · rw [e]; simp only [PV]; rw [tx, ty, tz]
  · rw [e]
    obtain ⟨ib, -, bo⟩ := sl_geom h b o₀
    obtain bo' := bo hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ib
    refine PV.of_words fun x hx => (show Unch base _ s.mem t.mem from ot).wordsVal (fun w hw => ?_) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [ib.1.1, ib.2.1.1, ib.2.2.1, nw])
    obtain g := bo' x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at g hw
    rcases hw with rfl | rfl | rfl
    · exact g.1
    · exact g.2.1
    · exact g.2.2

end

/-! ## The in-place point functions on the comb's slots -/

theorem enc_ge3 {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) : ∀ w ∈ wIdsW, 3 ≤ w → pAt k ≤ enc k false w := by
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega_using [hk3, hk6]
  all_goals decide

theorem enc_notP {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    ∀ w ∈ wIdsW, (w < 3 ∨ 6 ≤ w) → enc k false w + 8 * k ≤ pAt k ∨ qAt k ≤ enc k false w := by
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega_using [hk3, hk6]
  all_goals decide

section
variable {K : TCombCfg} {C : Curve}

theorem eb_O0 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 0 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.O.x K.L.M.n) := by
  rw [Eb, enc_0]; rfl
theorem eb_O1 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 1 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.O.y K.L.M.n) := by
  rw [Eb, enc_1]; rfl
theorem eb_O2 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 2 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.O.z K.L.M.n) := by
  rw [Eb, enc_2]; rfl
theorem eb_P0 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 3 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.P.x K.L.M.n) := by
  rw [Eb, enc_3]; rfl
theorem eb_P1 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 4 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.P.y K.L.M.n) := by
  rw [Eb, enc_4]; rfl
theorem eb_P2 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 5 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.P.z K.L.M.n) := by
  rw [Eb, enc_5]; rfl
theorem eb_Q0 (h : Layout K) (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 6 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.Q.x K.L.M.n) := by
  rw [Eb, enc_6, Q_eq h]; rfl
theorem eb_Q1 (h : Layout K) (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 7 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.Q.y K.L.M.n) := by
  rw [Eb, enc_7, Q_eq h]; rfl
theorem eb_Q2 (h : Layout K) (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 8 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.Q.z K.L.M.n) := by
  rw [Eb, enc_8, Q_eq h]; rfl

/-- A call of an in-place point function on the comb's slots: `R` and `Q`
kept, `O` kept if `ops` writes no slot of it, `P` if none of `P`, and each
slot it writes of `O` and `P` holding what `ops` computes. -/
theorem callW4_ok (h : Layout K) {s : State} {base : Addr} (hw : WsReg s base) (hm : K.F.m = C.p)
    (hn : K.F.k = K.L.M.n) (hM : ModOk K.L.M.n C.p) (hodd : C.p % 2 = 1) (nm : String) {R : List Nat}
    {ops : List FOp} (hO : OpsOkW R ops)
    (hlt : ∀ x ∈ R, wordsVal s.mem base (enc K.L.M.n false x) K.L.M.n < C.p) :
    WP isa (opsCall K.F nm ops) s fun t => Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      ((∀ op ∈ ops, 3 ≤ op.out) → PV K t.mem base K.O = PV K s.mem base K.O) ∧
      ((∀ op ∈ ops, op.out < 3 ∨ 6 ≤ op.out) → PV K t.mem base K.P = PV K s.mem base K.P) ∧
      ∀ j < 6, j ∈ validAfter ops R → wordsVal t.mem base (enc K.L.M.n false j) K.L.M.n < C.p ∧
        Eb K.L.M.n C.p false t.mem base j = runOps ops (Eb K.L.M.n C.p false s.mem base) j := by
  have nw := hw.nowrap
  obtain ⟨h1, h2, he, hb3, ha, hq, hp, ho, -, -⟩ := lay_nums h.point.k3 h.point.k6
  simp only [elemBytes] at he hb3 ha hq hp ho h1
  have low := h.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨rx, ry, rz, -, -⟩ := low
  refine WP.mono (opsCallW_ok hm hn hM hodd h.point.k3 h.point.k6 nm hO hw hlt) fun t ⟨kt, ot, kp, vt⟩ =>
    ⟨kt, outs_lw ot, ?_, ?_, fun hw' => ?_, fun hw' => ?_, vt⟩
  · refine PV.of_words fun x hx => (show Unch base _ s.mem t.mem from ot).wordsVal (fun w hw => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hw
      rcases hw with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
        exact .inl (by dsimp only; omega_using [h1, h2, he, hb3, ha, hq, hp, ho, rx, ry, rz])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [h1, h2, he, hb3, ha, hq, hp, ho, rx, ry, rz]
  · refine PV.of_words fun x hx => (show Unch base _ s.mem t.mem from ot).wordsVal (fun w hw => ?_) ?_
    · simp only [Q_eq h, elemBytes, List.mem_cons, List.not_mem_nil, or_false] at hx hw
      rcases hw with rfl | rfl
      · exact .inr (by dsimp only; rcases hx with rfl | rfl | rfl <;> omega_using [hq, hp, ho])
      · exact .inl (by dsimp only; rcases hx with rfl | rfl | rfl <;> omega_using [h1, h2, he, hb3, ha, hq])
    · simp only [Q_eq h, elemBytes, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [h1, h2, he, hb3, ha, hq]
  · refine PV.of_words fun x hx => kp x ?_ fun op hop => ?_
    · simp only [TCombCfg.O, ptAt, elemBytes, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [hb3, ha, hq, hp, ho]
    · obtain g := enc_ge3 h.point.k3 h.point.k6 op.out (hO.slots op hop).1 (hw' op hop)
      simp only [TCombCfg.O, ptAt, elemBytes, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact .inr (by rcases hx with rfl | rfl | rfl <;> omega_using [hp, ho, g])
  · refine PV.of_words fun x hx => kp x ?_ fun op hop => ?_
    · simp only [TCombCfg.P, ptAt, elemBytes, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [hb3, ha, hq, hp]
    · obtain g := enc_notP h.point.k3 h.point.k6 op.out (hO.slots op hop).1 (hw' op hop)
      simp only [TCombCfg.P, ptAt, elemBytes, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases g with g | g
      · exact .inl (by rcases hx with rfl | rfl | rfl <;> omega_using [hp, g])
      · exact .inr (by rcases hx with rfl | rfl | rfl <;> omega_using [hq, hp, g])

end

/-! ## The complete addition into `O` -/

section
variable {K : TCombCfg} {C : Curve}

/-- The complete addition of the form `f` from `P` and `Q` into `O` (`Q`
affine if `aff`), from `P = A` and `Q = E`, `a` and the form's `b`. -/
theorem formP_ok (hC : Law C) {f : CombForm} (hfo : FormOk C f) (aff : Bool)
    {s : State} {base : Addr} (h : Layout K) (hw : WsReg s base)
    (hm : K.F.m = C.p) (hn : K.F.k = K.L.M.n) (hM : ModOk K.L.M.n C.p) (hodd : C.p % 2 = 1)
    (hlt : ∀ x ∈ [K.P.x, K.P.y, K.P.z, K.Q.x, K.Q.y, K.Q.z, aAt K.L.M.n, b3At K.L.M.n],
      wordsVal s.mem base x K.L.M.n < C.p)
    {A E : Point C} (hA : onCurve C A = true) (hE : onCurve C E = true)
    (ha : tmv C K.L.M.n base s (aAt K.L.M.n) = Fin.ofNat C.p C.a)
    (hb : tmv C K.L.M.n base s (b3At K.L.M.n) = Fin.ofNat C.p (f.b3 C.b))
    (hz : aff = true → tmv C K.L.M.n base s K.Q.z = 1)
    (hAp : Rep C (tmv C K.L.M.n base s K.P.x) (tmv C K.L.M.n base s K.P.y) (tmv C K.L.M.n base s K.P.z) A)
    (hEp : Rep C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z) E) :
    WP isa (formCall K.F f aff) s fun t =>
      Rk fnClob s t ∧
      Outs base [(oAt K.L.M.n, 3 * elemBytes K.L.M.n), (ownAt K.L.M.n, 4096 - ownAt K.L.M.n)] s.mem t.mem ∧
      (∀ x ∈ [K.O.x, K.O.y, K.O.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.O.x) (tmv C K.L.M.n base t K.O.y) (tmv C K.L.M.n base t K.O.z)
        (Spec.Weierstrass.add A E) := by
  have hlt' := rIds_lt_of (k := K.L.M.n) (m := C.p) false (mem := s.mem) (base := base) (by
    simpa only [TCombCfg.P, TCombCfg.Q, ptAt, h.qAt, Bool.false_eq_true, ↓reduceIte] using hlt)
  refine WP.mono (formCallAt_ok (S := K.F) hn hm hM hodd h.point.k3 h.point.k6 f aff hw hlt')
    fun t ⟨kt, ot, lt, eqv⟩ => ?_
  refine ⟨kt, ot, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have l0 := lt 0 (by decide)
    have l1 := lt 1 (by decide)
    have l2 := lt 2 (by decide)
    rw [enc_0] at l0; rw [enc_1] at l1; rw [enc_2] at l2
    exact ⟨l0, l1, l2⟩
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [Eb, Eb, Eb, enc_0, enc_1, enc_2, Prod.mk.injEq, Prod.mk.injEq] at eqv
    obtain ⟨e0, e1, e2⟩ := eqv
    simp only [O_eq]
    rw [e0, e1, e2]
    generalize hE' : Eb K.L.M.n C.p false s.mem base = Ev
    rw [ops_eq]
    obtain k6 : runOps (ofN (formN f aff) sId pId qId oId) Ev 0 =
        runOps (formN f aff) (fun y => Ev (rcbσ sId pId qId oId y)) 6 := ofN_run (formN_ok f aff) rcbIds_apart Ev 6
    obtain k7 : runOps (ofN (formN f aff) sId pId qId oId) Ev 1 =
        runOps (formN f aff) (fun y => Ev (rcbσ sId pId qId oId y)) 7 := ofN_run (formN_ok f aff) rcbIds_apart Ev 7
    obtain k8 : runOps (ofN (formN f aff) sId pId qId oId) Ev 2 =
        runOps (formN f aff) (fun y => Ev (rcbσ sId pId qId oId y)) 8 := ofN_run (formN_ok f aff) rcbIds_apart Ev 8
    rw [k6, k7, k8]
    refine formN_rep (e := fun y => Ev (rcbσ sId pId qId oId y)) hC hfo hA hE ?_ ?_ ?_ ?_ ?_
    · show Ev 9 = _
      rw [← hE', ← ha, Eb, enc_9]
    · show Ev 10 = _
      rw [← hE', ← hb, Eb, enc_10]
    · intro haff
      show Ev 8 = _
      rw [← hE', ← hz haff, eb_Q2 h]
    · show Rep C (Ev 3) (Ev 4) (Ev 5) A
      rw [← hE', eb_P0, eb_P1, eb_P2]
      exact hAp
    · show Rep C (Ev 6) (Ev 7) (Ev 8) E
      rw [← hE', eb_Q0 h, eb_Q1 h, eb_Q2 h]
      exact hEp

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- The bounds the calls need, from the inputs and the bounds of `P` and `Q`. -/
theorem callBounds {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s)
    (lp : ∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s.mem base x K.L.M.n < C.p)
    (lq : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal s.mem base x K.L.M.n < C.p) :
    ∀ x ∈ [K.P.x, K.P.y, K.P.z, K.Q.x, K.Q.y, K.Q.z, aAt K.L.M.n, b3At K.L.M.n],
      wordsVal s.mem base x K.L.M.n < C.p := by
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lp lq ⊢
  exact ⟨lp.1, lp.2.1, lp.2.2, lq.1, lq.2.1, lq.2.2, iv.coeffA ▸ Nat.mod_lt _ hp, iv.coeffB ▸ Nat.mod_lt _ hp⟩

theorem coeffA_val (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) :
    tmv C K.L.M.n base s (aAt K.L.M.n) = Fin.ofNat C.p C.a := by
  show toM _ _ _ = _
  rw [iv.coeffA, toM_mont h.unit]

theorem coeffB_val (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) :
    tmv C K.L.M.n base s (b3At K.L.M.n) = Fin.ofNat C.p ((CombForm.ofA C.p C.a).b3 C.b) := by
  show toM _ _ _ = _
  rw [iv.coeffB, toM_mont h.unit]

/-- The entry, affine. -/
theorem entry_affine (hC : Law C) {s : State} {base : Addr} {E : Point C}
    (pq : Rep C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z) E)
    (zq : tmv C K.L.M.n base s K.Q.z = 1) :
    E = .affine (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) := by
  rw [zq] at pq; exact Rep.eq_affine hC pq

end

/-! ## The formulas in place -/

theorem apartP : RcbApart sId oId qId pId := ⟨by decide, by decide⟩

theorem jmaddP_okW : OpsOkW rIds (jmaddIP sId pId qId) := ⟨by decide, by decide, by decide, by decide⟩
theorem jmaddO_okW : OpsOkW rIdsW (jmaddIP sId oId qId) := ⟨by decide, by decide, by decide, by decide⟩
theorem dblP_okW : OpsOkW rIds (dblJMulT sId pId) := ⟨by decide, by decide, by decide, by decide⟩
theorem dblO_okW : OpsOkW rIdsW (dblJMulT sId oId) := ⟨by decide, by decide, by decide, by decide⟩
theorem tohP_okW : OpsOkW rIds (jtohIP sId pId) := ⟨by decide, by decide, by decide, by decide⟩
theorem tohO_okW : OpsOkW rIdsW (jtohIP sId oId) := ⟨by decide, by decide, by decide, by decide⟩

/-! ## The additions and doublings in place -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

theorem pLt_of {mem : Mem} {base : Addr}
    (h : ∀ j, 3 ≤ j → j < 6 → wordsVal mem base (enc K.L.M.n false j) K.L.M.n < C.p) :
    PLt K C base mem K.P := by
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_⟩
  · have := h 3 (by decide) (by decide); rwa [enc_3] at this
  · have := h 4 (by decide) (by decide); rwa [enc_4] at this
  · have := h 5 (by decide) (by decide); rwa [enc_5] at this

theorem oLt_of {mem : Mem} {base : Addr}
    (h : ∀ j, j < 3 → wordsVal mem base (enc K.L.M.n false j) K.L.M.n < C.p) :
    PLt K C base mem K.O := by
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_⟩
  · have := h 0 (by decide); rwa [enc_0] at this
  · have := h 1 (by decide); rwa [enc_1] at this
  · have := h 2 (by decide); rwa [enc_2] at this

/-- The bounds a call reads, from `P`'s and `Q`'s and the inputs'. -/
theorem bounds8 (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) (lp : PLt K C base s.mem K.P) (lq : PLt K C base s.mem K.Q) :
    ∀ x ∈ rIds, wordsVal s.mem base (enc K.L.M.n false x) K.L.M.n < C.p :=
  rIds_lt_of false (by
    simpa only [TCombCfg.P, TCombCfg.Q, ptAt, h.layout.qAt, Bool.false_eq_true, ↓reduceIte] using
      callBounds iv lp lq)

/-- ... and `O`'s. -/
theorem bounds11 (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) (lo : PLt K C base s.mem K.O) (lp : PLt K C base s.mem K.P)
    (lq : PLt K C base s.mem K.Q) :
    ∀ x ∈ rIdsW, wordsVal s.mem base (enc K.L.M.n false x) K.L.M.n < C.p := by
  intro x hx
  obtain h8 := bounds8 h iv lp lq
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  by_cases h3 : x < 3
  · obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega_using [h3]
    · rw [enc_0]; exact lo.1
    · rw [enc_1]; exact lo.2.1
    · rw [enc_2]; exact lo.2.2
  · exact h8 x (by
      simp only [rIdsW, rIds, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      omega_using [hx, h3])

/-- `P = P + Q` in place by the incomplete Jacobian mixed addition, for `P`
neither `O` nor the entry. -/
theorem jmaddP_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C}
    (hA : onCurve C A = true) (hE : onCurve C E = true)
    (jp : JAt K C base s K.P A) (qa : QAt K C base s E) (hA0 : A ≠ .infinity) (hne : A ≠ E) :
    WP isa (opsCall K.F "jmadd" (jmaddIP sId pId qId)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.O = PV K s.mem base K.O ∧ JAt K C base t K.P (Spec.Weierstrass.add A E) := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "jmadd" jmaddP_okW
    (bounds8 h iv jp.1 qa.1.1)) fun t ⟨kt, ut, rt, qt, ot, _, vt⟩ =>
      ⟨kt, ut, rt, qt, ot (by decide), pLt_of fun j h1 h2 => (vt j h2 (by
        simp only [jmaddIP, sId, pId, qId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
        omega_using [h1, h2])).1, ?_⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r : (runOps (jmaddIP sId pId qId) (Eb K.L.M.n C.p false s.mem base) 3, runOps (jmaddIP sId pId qId) (Eb K.L.M.n C.p false s.mem base) 4,
      runOps (jmaddIP sId pId qId) (Eb K.L.M.n C.p false s.mem base) 5) =
      maddJF (Eb K.L.M.n C.p false s.mem base 3) (Eb K.L.M.n C.p false s.mem base 4) (Eb K.L.M.n C.p false s.mem base 5) (Eb K.L.M.n C.p false s.mem base 6) (Eb K.L.M.n C.p false s.mem base 7) :=
    jmaddIP_runA apartP _
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_P0, r.1] at e3
  rw [eb_P1, r.2.1] at e4
  rw [eb_P2, r.2.2] at e5
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e3, e4, e5, eb_P0, eb_P1, eb_P2, eb_Q0 h.layout, eb_Q1 h.layout]
  obtain eE := entry_affine hC qa.2.2 qa.1.2
  subst eE
  exact InvJ.madd hC ha3 hA hE jp.2 (invJ_z_ne jp.2 hA0) hne

/-- `O = O + Q` in place by the incomplete Jacobian mixed addition. -/
theorem jmaddO_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C}
    (hA : onCurve C A = true) (hE : onCurve C E = true)
    (jo : JAt K C base s K.O A) (lp : PLt K C base s.mem K.P) (qa : QAt K C base s E)
    (hA0 : A ≠ .infinity) (hne : A ≠ E) :
    WP isa (opsCall K.F "jmadd_o" (jmaddIP sId oId qId)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.P = PV K s.mem base K.P ∧ JAt K C base t K.O (Spec.Weierstrass.add A E) := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "jmadd_o" jmaddO_okW
    (bounds11 h iv jo.1 lp qa.1.1)) fun t ⟨kt, ut, rt, qt, _, pt, vt⟩ =>
      ⟨kt, ut, rt, qt, pt (by decide), oLt_of fun j h2 => (vt j (by omega_using [h2]) (by
        simp only [jmaddIP, sId, oId, qId, validAfter, FOp.out, rIdsW, List.mem_cons, List.not_mem_nil, or_false]
        omega_using [h2])).1, ?_⟩
  obtain e0 := (vt 0 (by decide) (by decide)).2
  obtain e1 := (vt 1 (by decide) (by decide)).2
  obtain e2 := (vt 2 (by decide) (by decide)).2
  obtain r : (runOps (jmaddIP sId oId qId) (Eb K.L.M.n C.p false s.mem base) 0, runOps (jmaddIP sId oId qId) (Eb K.L.M.n C.p false s.mem base) 1,
      runOps (jmaddIP sId oId qId) (Eb K.L.M.n C.p false s.mem base) 2) =
      maddJF (Eb K.L.M.n C.p false s.mem base 0) (Eb K.L.M.n C.p false s.mem base 1) (Eb K.L.M.n C.p false s.mem base 2) (Eb K.L.M.n C.p false s.mem base 6) (Eb K.L.M.n C.p false s.mem base 7) :=
    jmaddIP_runA rcbIds_apart _
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_O0, r.1] at e0
  rw [eb_O1, r.2.1] at e1
  rw [eb_O2, r.2.2] at e2
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e0, e1, e2, eb_O0, eb_O1, eb_O2, eb_Q0 h.layout, eb_Q1 h.layout]
  obtain eE := entry_affine hC qa.2.2 qa.1.2
  subst eE
  exact InvJ.madd hC ha3 hA hE jo.2 (invJ_z_ne jo.2 hA0) hne

/-- `P = 2 P` in place. -/
theorem dblP_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} (hA : onCurve C A = true)
    (jp : JAt K C base s K.P A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "jdbl" (dblJMulT sId pId)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.O = PV K s.mem base K.O ∧ JAt K C base t K.P (Spec.Weierstrass.add A A) := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "jdbl" dblP_okW
    (bounds8 h iv jp.1 lq)) fun t ⟨kt, ut, rt, qt, ot, _, vt⟩ =>
      ⟨kt, ut, rt, qt, ot (by decide), pLt_of fun j h1 h2 => (vt j h2 (by
        simp only [dblJMulT, sId, pId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
        omega_using [h1, h2])).1, ?_⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r : (runOps (dblJMulT sId pId) (Eb K.L.M.n C.p false s.mem base) 3, runOps (dblJMulT sId pId) (Eb K.L.M.n C.p false s.mem base) 4,
      runOps (dblJMulT sId pId) (Eb K.L.M.n C.p false s.mem base) 5) = dblJF (Eb K.L.M.n C.p false s.mem base 3) (Eb K.L.M.n C.p false s.mem base 4) (Eb K.L.M.n C.p false s.mem base 5) :=
    dbl_runA apartP _
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_P0, ← eb_P1, ← eb_P2, e3, e4, e5]
  refine InvJ.dbl' hC ha3 hA ?_ r
  rw [eb_P0, eb_P1, eb_P2]
  exact jp.2

/-- `O = 2 O` in place. -/
theorem dblO_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} (hA : onCurve C A = true)
    (jo : JAt K C base s K.O A) (lp : PLt K C base s.mem K.P) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "jdbl_o" (dblJMulT sId oId)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.P = PV K s.mem base K.P ∧ JAt K C base t K.O (Spec.Weierstrass.add A A) := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "jdbl_o" dblO_okW
    (bounds11 h iv jo.1 lp lq)) fun t ⟨kt, ut, rt, qt, _, pt, vt⟩ =>
      ⟨kt, ut, rt, qt, pt (by decide), oLt_of fun j h2 => (vt j (by omega_using [h2]) (by
        simp only [dblJMulT, sId, oId, validAfter, FOp.out, rIdsW, List.mem_cons, List.not_mem_nil, or_false]
        omega_using [h2])).1, ?_⟩
  obtain e0 := (vt 0 (by decide) (by decide)).2
  obtain e1 := (vt 1 (by decide) (by decide)).2
  obtain e2 := (vt 2 (by decide) (by decide)).2
  obtain r : (runOps (dblJMulT sId oId) (Eb K.L.M.n C.p false s.mem base) 0, runOps (dblJMulT sId oId) (Eb K.L.M.n C.p false s.mem base) 1,
      runOps (dblJMulT sId oId) (Eb K.L.M.n C.p false s.mem base) 2) = dblJF (Eb K.L.M.n C.p false s.mem base 0) (Eb K.L.M.n C.p false s.mem base 1) (Eb K.L.M.n C.p false s.mem base 2) :=
    dbl_runA rcbIds_apart _
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_O0, ← eb_O1, ← eb_O2, e0, e1, e2]
  refine InvJ.dbl' hC ha3 hA ?_ r
  rw [eb_O0, eb_O1, eb_O2]
  exact jo.2

/-- `P` to homogeneous coordinates in place, for `P` not `O`. -/
theorem tohP_ok (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C}
    (jp : JAt K C base s K.P A) (lq : PLt K C base s.mem K.Q) (hA0 : A ≠ .infinity) :
    WP isa (opsCall K.F "jtoh" (jtohIP sId pId)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.O = PV K s.mem base K.O ∧ HAt K C base t K.P A := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "jtoh" tohP_okW
    (bounds8 h iv jp.1 lq)) fun t ⟨kt, ut, rt, qt, ot, _, vt⟩ =>
      ⟨kt, ut, rt, qt, ot (by decide), pLt_of fun j h1 h2 => (vt j h2 (by
        simp only [jtohIP, sId, pId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
        omega_using [h1, h2])).1, ?_⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r : (runOps (jtohIP sId pId) (Eb K.L.M.n C.p false s.mem base) 3, runOps (jtohIP sId pId) (Eb K.L.M.n C.p false s.mem base) 4, runOps (jtohIP sId pId) (Eb K.L.M.n C.p false s.mem base) 5) =
      (Eb K.L.M.n C.p false s.mem base 3 * Eb K.L.M.n C.p false s.mem base 5, Eb K.L.M.n C.p false s.mem base 4, Eb K.L.M.n C.p false s.mem base 5 * Eb K.L.M.n C.p false s.mem base 5 * Eb K.L.M.n C.p false s.mem base 5) :=
    toh_runA apartP _
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_P0, ← eb_P1, ← eb_P2, e3, e4, e5, r.1, r.2.1, r.2.2, eb_P0, eb_P1, eb_P2]
  exact invJ_rep jp.2 hA0

/-- `O` to homogeneous coordinates in place, for `O` not `O`. -/
theorem tohO_ok (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C}
    (jo : JAt K C base s K.O A) (lp : PLt K C base s.mem K.P) (lq : PLt K C base s.mem K.Q)
    (hA0 : A ≠ .infinity) :
    WP isa (opsCall K.F "jtoh_o" (jtohIP sId oId)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.P = PV K s.mem base K.P ∧ HAt K C base t K.O A := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "jtoh_o" tohO_okW
    (bounds11 h iv jo.1 lp lq)) fun t ⟨kt, ut, rt, qt, _, pt, vt⟩ =>
      ⟨kt, ut, rt, qt, pt (by decide), oLt_of fun j h2 => (vt j (by omega_using [h2]) (by
        simp only [jtohIP, sId, oId, validAfter, FOp.out, rIdsW, List.mem_cons, List.not_mem_nil, or_false]
        omega_using [h2])).1, ?_⟩
  obtain e0 := (vt 0 (by decide) (by decide)).2
  obtain e1 := (vt 1 (by decide) (by decide)).2
  obtain e2 := (vt 2 (by decide) (by decide)).2
  obtain r : (runOps (jtohIP sId oId) (Eb K.L.M.n C.p false s.mem base) 0, runOps (jtohIP sId oId) (Eb K.L.M.n C.p false s.mem base) 1, runOps (jtohIP sId oId) (Eb K.L.M.n C.p false s.mem base) 2) =
      (Eb K.L.M.n C.p false s.mem base 0 * Eb K.L.M.n C.p false s.mem base 2, Eb K.L.M.n C.p false s.mem base 1, Eb K.L.M.n C.p false s.mem base 2 * Eb K.L.M.n C.p false s.mem base 2 * Eb K.L.M.n C.p false s.mem base 2) :=
    toh_runA rcbIds_apart _
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_O0, ← eb_O1, ← eb_O2, e0, e1, e2, r.1, r.2.1, r.2.2, eb_O0, eb_O1, eb_O2]
  exact invJ_rep jo.2 hA0

/-- `dblB`: `P = 2 P` and `O = 2 O`, in place. -/
theorem dblB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (iv : HCurveInputs K C tbl base T B hb st s) {A Tp : Point C}
    (hA : onCurve C A = true) (hT : onCurve C Tp = true)
    (jp : JAt K C base s K.P A) (jo : JAt K C base s K.O Tp) (lq : PLt K C base s.mem K.Q) :
    WP isa K.dblB s fun t => Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      JAt K C base t K.P (Spec.Weierstrass.add A A) ∧ JAt K C base t K.O (Spec.Weierstrass.add Tp Tp) ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q := by
  apply WP.of_syms
  unfold TCombCfg.dblB
  refine WP.seq (WP.mono_syms (dblP_ok h hC ha3 iv hA jp lq) fun u ⟨ku, uu, _, qu, ou, pu⟩ syu => ?_)
  obtain iu := h.keep iv hd ku (by decide) uu syu
  refine WP.mono (dblO_ok h hC ha3 iu hT (jo.congr ou) pu.1 (lq.congr qu)) fun t ⟨kt, ut, _, qt, pt, ot⟩ _ =>
    ⟨ku.trans kt, unch_lw uu ut, pu.congr pt, ot, qt.trans qu⟩

/-- `sumB`: `R = P + O`, both Jacobian and neither `O`, by the complete
addition. -/
theorem sumB_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (iv : HCurveInputs K C tbl base T B hb st s) {A Tp : Point C}
    (hA : onCurve C A = true) (hT : onCurve C Tp = true)
    (jp : JAt K C base s K.P A) (jo : JAt K C base s K.O Tp) (lq : PLt K C base s.mem K.Q)
    (hA0 : A ≠ .infinity) (hT0 : Tp ≠ .infinity) :
    WP isa (K.sumB (CombForm.ofA C.p C.a)) s fun t => Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      HAt K C base t K.L.R (Spec.Weierstrass.add A Tp) := by
  apply WP.of_syms
  unfold TCombCfg.sumB
  refine WP.seq (WP.mono_syms (tohP_ok h iv jp lq hA0) fun v₁ ⟨k₁, u₁, _, q₁, o₁, p₁⟩ sy₁ => ?_)
  obtain i₁ := h.keep iv hd k₁ (by decide) u₁ sy₁
  refine WP.seq (WP.mono_syms (tohO_ok h i₁ (jo.congr o₁) p₁.1 (lq.congr q₁) hT0)
    fun v₂ ⟨k₂, u₂, _, _, p₂, o₂⟩ sy₂ => ?_)
  obtain i₂ := h.keep i₁ hd k₂ (by decide) u₂ sy₂
  refine WP.seq (WP.mono_syms (copy4_ok h.layout i₂.wsr .q .o) fun v₃ ⟨k₃, u₃, c₃⟩ sy₃ => ?_)
  obtain i₃ := h.keep i₂ hd (k₃.rk (rs' := fnClob)) (by decide) u₃ sy₃
  obtain hp₃ : HAt K C base v₃ K.P A := (p₁.congr p₂).congr (c₃ .p)
  obtain hq₃ : HAt K C base v₃ K.Q Tp := o₂.congr (c₃ .q)
  refine WP.seq (WP.mono_syms (formP_ok hC (formOk_ofA C) false h.layout i₃.wsr h.fieldM
    h.fieldK h.modulus h.odd (callBounds i₃ hp₃.1 hq₃.1) hA hT (coeffA_val h i₃) (coeffB_val h i₃)
    (fun e => absurd e (by decide)) hp₃.2 hq₃.2) fun v₅ ⟨k₅, u₅, l₅, r₅⟩ _ => ?_)
  refine WP.mono (copy4_ok h.layout (i₃.wsr.of_rk k₅) .r .o) fun t ⟨kt, ut, ct⟩ _ =>
    ⟨k₁.trans (k₂.trans ((k₃.rk (by decide)).trans (k₅.trans (kt.rk (by decide))))),
      unch_lw (unch_lw (unch_lw (unch_lw u₁ u₂) u₃) (outs3_lw u₅)) ut,
      HAt.congr (p' := K.O) (ct .r) ⟨l₅, r₅⟩⟩

end

/-! ## The counter -/

theorem ofNat_sub_eq_zero {c v : Nat} (hc : c < 2 ^ 64) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 c - BitVec.ofNat 64 v = 0#64 ↔ c = v := by
  constructor
  · intro e
    have e' : BitVec.ofNat 64 c = BitVec.ofNat 64 v := by
      have := congrArg (· + BitVec.ofNat 64 v) e
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using this
    have := congrArg BitVec.toNat e'
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hv] at this
  · rintro rfl; exact BitVec.sub_self _

theorem eval_zero_sub {s : State} {r : Reg} {c v : Nat} (h : s.gpr r = BitVec.ofNat 64 c - BitVec.ofNat 64 v)
    (hc : c < 2 ^ 64) (hv : v < 2 ^ 64) : isa.eval (.zero .d r) s = some (decide (c = v)) := by
  simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, h, Option.some.injEq]
  by_cases e : c = v
  · rw [decide_eq_true e, (ofNat_sub_eq_zero hc hv).mpr e]; rfl
  · rw [decide_eq_false e]
    exact beq_eq_false_iff_ne.mpr fun e' => e ((ofNat_sub_eq_zero hc hv).mp e')

theorem eval_nonzero_sub {s : State} {r : Reg} {c v : Nat} (h : s.gpr r = BitVec.ofNat 64 c - BitVec.ofNat 64 v)
    (hc : c < 2 ^ 64) (hv : v < 2 ^ 64) : isa.eval (.nonzero .d r) s = some (decide (c ≠ v)) := by
  simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, h, Option.some.injEq]
  by_cases e : c = v
  · rw [decide_eq_false (fun h' => h' e), (ofNat_sub_eq_zero hc hv).mpr e]; rfl
  · rw [decide_eq_true e]
    exact bne_iff_ne.mpr fun e' => e ((ofNat_sub_eq_zero hc hv).mp e')

theorem eval_zero_ofNat {s : State} {r : Reg} {x : Nat} (h : s.gpr r = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    isa.eval (.zero .d r) s = some (decide (x = 0)) :=
  eval_zero_sub (v := 0) (by rw [h]; exact (BitVec.sub_zero _).symm) hx (by decide)

/-- `r6 = r31 - v`, from `r31 = c`. -/
theorem cIs_ok {s : State} {c v : Nat} (hv : v < 2 ^ 15) (g : s.gpr .r31 = BitVec.ofNat 64 c) :
    WP isa (.block (cIs v)) s fun t =>
      t.gpr .r6 = BitVec.ofNat 64 c - BitVec.ofNat 64 v ∧ Kp [.r6] s t ∧ t.mem = s.mem := by
  refine wp_step (exec_subi (by decide) (by omega_using [hv])) (WP.block_nil ⟨?_, Kp.write _ _ (by decide), rfl⟩)
  simp only [write_gpr, ite_true, g]

/-- `r31 += 1`, then `r6 = r31 - J`, from `r31 = c`. -/
theorem cNext_ok {s : State} {c J : Nat} (hJ : J < 2 ^ 15) (g : s.gpr .r31 = BitVec.ofNat 64 c) :
    WP isa (.block (cNext J)) s fun t => t.gpr .r31 = BitVec.ofNat 64 (c + 1) ∧
      t.gpr .r6 = BitVec.ofNat 64 (c + 1) - BitVec.ofNat 64 J ∧ Kp [.r31, .r6] s t ∧ t.mem = s.mem := by
  refine wp_step (exec_addi (by decide) (by decide)) (wp_step (exec_subi (by decide) (by omega_using [hJ]))
    (WP.block_nil ⟨?_, ?_, (Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide)), rfl⟩))
  · simp only [write_gpr, reduceCtorEq, ite_false, ite_true, g, BitVec.ofNat_add]
  · simp only [write_gpr, reduceCtorEq, ite_false, ite_true, g, BitVec.ofNat_add]

/-- A loop whose body takes the invariant from `c` to `c + 1` and sets
`r6 = c + 1 - n`, run from `0` up to `n ≥ 1`. -/
theorem upLoop_ok {body : Prog isa} {Inv : Nat → State → Prop} {Q : State → Prop} {n : Nat}
    (hstep : ∀ c s, c < n → Inv c s → WP isa body s fun s' =>
      Inv (c + 1) s' ∧ s'.gpr .r6 = BitVec.ofNat 64 (c + 1) - BitVec.ofNat 64 n)
    (hQ : ∀ s, Inv n s → Q s) (hn : 1 ≤ n) (hn64 : n < 2 ^ 64) {s : State} (hs : Inv 0 s) :
    WP isa (.loop body (.nonzero .d .r6)) s Q := by
  refine WP.loop (M := isa) (fun j s => ∃ c, j = n - c ∧ c < n ∧ Inv c s) (fun j s ⟨c, hj, hc, hi⟩ => ?_) n s
    ⟨0, by omega_using [], hn, hs⟩
  refine WP.mono (hstep c s hc hi) fun s' ⟨hi', h6⟩ => ?_
  have he := eval_nonzero_sub h6 (by omega_using [hc, hn64]) hn64
  by_cases hcn : c + 1 = n
  · exact .inl ⟨by rw [he, decide_eq_false (fun h' => h' hcn)], hQ s' (by rw [← hcn]; exact hi')⟩
  · exact .inr ⟨by rw [he, decide_eq_true hcn], n - (c + 1), by omega_using [hj, hc],
      c + 1, rfl, by omega_using [hc, hcn], hi'⟩

/-! ## A round's combs -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- What the comb keeps at every step: the inputs, and the registers and
memory but `powClob` and `writes` since `s₀`. -/
structure ABase (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb st : Nat)
    (s₀ s : State) : Prop where
  inp : HCurveInputs K C tbl base T B hb st s
  keep : Rk powClob s₀ s
  unch : Unch base (writes K) s₀.mem s.mem

theorem ABase.next (h : HConfig K C P tbl st hb) {base T : Addr} {B : Nat} {s₀ s t : State}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (I : ABase K C tbl base T B hb st s₀ s) (k : Rk powClob s t)
    (U : Unch base (loopWrites K) s.mem t.mem) (sy : t.syms = s.syms) : ABase K C tbl base T B hb st s₀ t :=
  ⟨h.keep I.inp hd k (by decide) U sy, I.keep.trans k,
    (I.unch.trans (U.cover h.layout.loop_cover)).cover fun w hw => ⟨w, by
      simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩⟩

/-- Before comb `c` of round `i` (`r31 = c`): `P` holds the one accumulator
`[2 hAccJ (i + 1) + hPre i c]P` (once there is one: from round `st - 1`'s
comb `1`), `O` the tops' `[2 hAccT (i + 1)]P` (below round `st - 1`), and
after round `i`'s top comb `[2 hAccT (i + 1) + hDig (J - 1) i]P`; `Q` an
affine entry after comb `0`. -/
def BInv (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (i c : Nat) (s : State) : Prop :=
  ABase K C tbl base T B hb st s₀ s ∧ s.gpr .r31 = BitVec.ofNat 64 c ∧
  ((1 ≤ c ∨ i + 1 < st) → JAt K C base s K.P
    (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min c (K.J - 1))) P)) ∧
  ((i + 1 < st ∨ c = K.J) → JAt K C base s K.O
    (zmul (2 * hAccT B K.w st K.J (i + 1) + (if c = K.J then hDig B K.w st (K.J - 1) i else 0)) P)) ∧
  (1 ≤ c → QOk K C base s)

/-- The top comb: `O` is loaded with the entry in round `st - 1`, and else
the entry added to it in place. -/
theorem topB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) {w : State}
    {base T : Addr} {B i : Nat} (hi : i < st) (iw : HCurveInputs K C tbl base T B hb st w)
    (qa : QAt K C base w (zmul (hDig B K.w st (K.J - 1) i) P)) (lp : PLt K C base w.mem K.P)
    (jo : i + 1 < st → JAt K C base w K.O (zmul (2 * hAccT B K.w st K.J (i + 1)) P)) :
    WP isa (if decide (i + 1 = st) then .block (copyPt K.L.M.n K.O K.Q)
      else opsCall K.F "jmadd_o" (jmaddIP sId oId qId)) w
      fun a => Rk fnClob w a ∧ Unch base (loopWrites K) w.mem a.mem ∧
        PV K a.mem base K.P = PV K w.mem base K.P ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a K.O (zmul (2 * hAccT B K.w st K.J (i + 1) + hDig B K.w st (K.J - 1) i) P) := by
  obtain hP := h.hamb.onP
  by_cases hl : i + 1 = st
  · simp only [decide_eq_true hl, ↓reduceIte]
    refine WP.mono (copy4_ok h.layout iw.wsr .o .q) fun a ⟨ka, ua, ca⟩ =>
      ⟨ka.rk (by decide), ua, ca .p, ca .q, ?_⟩
    rw [hl, hAccT_top, Int.mul_zero, Int.zero_add]
    exact qa.jat.congr (ca .o)
  · simp only [decide_eq_false hl, Bool.false_eq_true, ↓reduceIte]
    have hi1 : i + 1 < st := by omega_using [hl, hi]
    have hJ2 := h.J2
    obtain ⟨hne, -, hT0⟩ := hamb_top_ne hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd (t := K.w) (s := st)
      (nc := K.J) h.st1 (by have := h.w2; omega_using [this])
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) hi B
    refine WP.mono (jmaddO_ok h hC hS.am3 iw (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
      (jo hi1) lp qa (hT0 hi1) hne) fun a ⟨ka, ua, _, qa', pa, ra⟩ => ⟨ka, ua, pa, qa', ?_⟩
    rw [← hC.add_zmul hP]; exact ra

/-- A comb below the top: `P` is loaded with the entry at round `st - 1`'s
comb `0`, and else the entry added to it in place. -/
theorem lowB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) {w : State}
    {base T : Addr} {B i c : Nat} (hi : i < st) (hc : c + 1 < K.J) (iw : HCurveInputs K C tbl base T B hb st w)
    (gw : w.gpr .r31 = BitVec.ofNat 64 c)
    (qa : QAt K C base w (zmul (hDig B K.w st c i) P))
    (jp : (1 ≤ c ∨ i + 1 < st) →
      JAt K C base w K.P (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i c) P)) :
    WP isa (if decide (i + 1 = st) then
        .ite (.zero .d .r31) (.block (copyPt K.L.M.n K.P K.Q)) (opsCall K.F "jmadd" (jmaddIP sId pId qId))
      else opsCall K.F "jmadd" (jmaddIP sId pId qId)) w
      fun a => Rk fnClob w a ∧ Unch base (loopWrites K) w.mem a.mem ∧
        PV K a.mem base K.O = PV K w.mem base K.O ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a K.P (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (c + 1)) P) := by
  obtain hP := h.hamb.onP
  have hJ2 := h.J2
  obtain jm : (1 ≤ c ∨ i + 1 < st) → WP isa (opsCall K.F "jmadd" (jmaddIP sId pId qId)) w
      fun a => Rk fnClob w a ∧ Unch base (loopWrites K) w.mem a.mem ∧
        PV K a.mem base K.O = PV K w.mem base K.O ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a K.P (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (c + 1)) P) := fun hg => by
    obtain ⟨hne, -, hA0⟩ := hamb_acc_ne (t := K.w) (s := st) (nc := K.J) hC hP h.hamb.dbl hS.nG hS.n0
      hS.cop hS.odd h.st1 (by have := h.w2; omega_using [this]) hJ2 hS.bound hi hc B
    refine WP.mono (jmaddP_ok h hC hS.am3 iw (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
      (jp hg) qa (hA0 hg) hne) fun a ⟨ka, ua, _, qa', oa, pa⟩ => ⟨ka, ua, oa, qa', ?_⟩
    rw [hPre_succ, ← Int.add_assoc, ← hC.add_zmul hP]
    exact pa
  by_cases hf : i + 1 = st
  · simp only [decide_eq_true hf, ↓reduceIte]
    apply WP.ite (decide (c = 0)) (eval_zero_ofNat gw (by omega_using [hc, h.J15]))
    · intro hc0
      obtain rfl : c = 0 := of_decide_eq_true hc0
      refine WP.mono (copy4_ok h.layout iw.wsr .p .q) fun a ⟨ka, ua, ca⟩ =>
        ⟨ka.rk (by decide), ua, ca .o, ca .q, ?_⟩
      rw [hf, hAccJ_top, Int.mul_zero, Int.zero_add,
        show hPre B K.w st i (0 + 1) = hDig B K.w st 0 i by simp [hPre, isum]]
      exact qa.jat.congr (ca .p)
    · intro hc0
      exact jm (.inl (Nat.pos_of_ne_zero (of_decide_eq_false hc0)))
  · simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte]
    exact jm (.inr (by omega_using [hf, hi]))

/-- Comb `c` of round `i`: its entry, then the branch, then the counter. -/
theorem stepB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    {s₀ s : State} {base T : Addr} {B i c : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hi : i < st) (hc : c < K.J) (I : BInv K C P tbl base T B hb st s₀ i c s) :
    WP isa (K.stepB hb st i (decide (i + 1 = st))) s fun t =>
      BInv K C P tbl base T B hb st s₀ i (c + 1) t ∧ t.gpr .r6 = BitVec.ofNat 64 (c + 1) - BitVec.ofNat 64 K.J := by
  apply WP.of_syms
  unfold TCombCfg.stepB
  obtain ⟨Ib, Ig, Ip, Ir, -⟩ := I
  have hJ2 := h.J2
  have hJ15 := h.J15
  refine WP.seq (WP.mono_syms (hentry_ok K h hC Ib.inp hi hc Ig hd)
    fun v ⟨kv, ov, _, lv, pv, zv, pk⟩ syv => ?_)
  obtain gv : v.gpr .r31 = BitVec.ofNat 64 c := by rw [kv.g, Ig]
  obtain iv := h.keep Ib.inp hd kv (by decide) ov syv
  obtain epv : PV K v.mem base K.P = PV K s.mem base K.P := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  obtain eov : PV K v.mem base K.O = PV K s.mem base K.O := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  refine WP.seq (WP.mono_syms (cIs_ok (v := K.J - 1) (by omega_using [hJ15]) gv) fun w ⟨zw, kw, mw⟩ syw => ?_)
  obtain iw := h.keep iv hd (kw.rk (rs' := fnClob)) (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r31 = BitVec.ofNat 64 c := by rw [kw.g, gv]
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (hDig B K.w st c i) P) :=
    QAt.congr (s := v) (ewv _) ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain branch : WP isa (.ite (.zero .d .r6)
      (if decide (i + 1 = st) then .block (copyPt K.L.M.n K.O K.Q)
        else opsCall K.F "jmadd_o" (jmaddIP sId oId qId))
      (if decide (i + 1 = st) then
        .ite (.zero .d .r31) (.block (copyPt K.L.M.n K.P K.Q)) (opsCall K.F "jmadd" (jmaddIP sId pId qId))
        else opsCall K.F "jmadd" (jmaddIP sId pId qId))) w fun a =>
      Rk fnClob w a ∧ Unch base (loopWrites K) w.mem a.mem ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
      ((1 ≤ c + 1 ∨ i + 1 < st) → JAt K C base a K.P
        (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min (c + 1) (K.J - 1))) P)) ∧
      ((i + 1 < st ∨ c + 1 = K.J) → JAt K C base a K.O
        (zmul (2 * hAccT B K.w st K.J (i + 1) +
          (if c + 1 = K.J then hDig B K.w st (K.J - 1) i else 0)) P)) := by
    apply WP.ite (decide (c = K.J - 1)) (eval_zero_sub zw (by omega_using [hc, hJ15]) (by omega_using [hJ15]))
    · intro hd'
      obtain ht : c = K.J - 1 := of_decide_eq_true hd'
      rw [ht] at qw
      obtain lpw : PLt K C base w.mem K.P :=
        (Ip (.inl (by omega_using [ht, hJ2]))).1.congr ((ewv _).trans epv)
      refine WP.mono (topB_ok h hC hS hi iw qw lpw fun hi1 => ?_) fun a ⟨ka, ua, pa, qa, ra⟩ =>
        ⟨ka, ua, qa, fun _ => ?_, fun _ => ?_⟩
      · obtain j := Ir (.inl hi1)
        rw [ite_eq_right (by omega_using [ht, hJ2]), Int.add_zero] at j
        exact j.congr ((ewv _).trans eov)
      · obtain j := Ip (.inl (by omega_using [ht, hJ2]))
        rw [show min (c + 1) (K.J - 1) = min c (K.J - 1) by omega_using [ht, hJ2]]
        exact j.congr (pa.trans ((ewv _).trans epv))
      · rw [ite_eq_left (by omega_using [ht, hJ2])]
        exact ra
    · intro hd'
      obtain ht : c ≠ K.J - 1 := of_decide_eq_false hd'
      refine WP.mono (lowB_ok h hC hS hi (by omega_using [ht, hc]) iw gw qw fun hg => ?_)
        fun a ⟨ka, ua, oa, qa, pa⟩ => ⟨ka, ua, qa, fun _ => ?_, fun hg => ?_⟩
      · obtain j := Ip hg
        rw [show min c (K.J - 1) = c by omega_using [ht, hc]] at j
        exact j.congr ((ewv _).trans epv)
      · rw [show min (c + 1) (K.J - 1) = c + 1 by omega_using [ht, hc]]; exact pa
      · obtain hi1 : i + 1 < st := hg.resolve_right (by omega_using [ht, hc])
        obtain j := Ir (.inl hi1)
        rw [ite_eq_right (by omega_using [hc])] at j
        rw [ite_eq_right (by omega_using [ht, hc])]
        exact j.congr (oa.trans ((ewv _).trans eov))
  refine WP.seq (WP.mono_syms branch fun a ⟨ka, ua, qa, pa, ra⟩ sya => ?_)
  obtain ga : a.gpr .r31 = BitVec.ofNat 64 c := by rw [ka.g, gw]
  refine WP.mono_syms (cNext_ok hJ15 ga) fun t ⟨gt, zt, kt, mt⟩ syt _ => ⟨⟨?_, gt, ?_, ?_, ?_⟩, zt⟩
  · refine Ib.next h hd ?_ ?_ (by rw [syt, sya, syw, syv])
    · exact (kv.mono (by decide)).trans ((kw.rk (by decide)).trans ((ka.mono (by decide)).trans
        (kt.rk (by decide))))
    · rw [mt]
      exact unch_lw ov (by rw [← mw]; exact ua)
  · intro g; exact (pa g).congr (by rw [mt])
  · intro g; exact (ra g).congr (by rw [mt])
  · intro _; exact (qw.1.congr qa).congr (by rw [mt])

/-- A round's combs from the first up. -/
theorem stepLoopB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    {s₀ s : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hi : i < st) (I : BInv K C P tbl base T B hb st s₀ i 0 s) :
    WP isa (.loop (K.stepB hb st i (decide (i + 1 = st))) (.nonzero .d .r6)) s
      fun t => BInv K C P tbl base T B hb st s₀ i K.J t := by
  have hJ2 := h.J2
  exact upLoop_ok (Inv := BInv K C P tbl base T B hb st s₀ i) (fun c t hc L => stepB_ok h hC hS hd hi hc L)
    (fun t L => L) (by omega_using [hJ2]) (by have := h.J15; omega_using [this]) I

end

/-! ## The rounds -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- Before round `k - 1`: below round `st - 1`, `P` holds `[hAccJ k]P`, `O`
`[hAccT k]P`, and `Q` an affine entry. -/
def BRounds (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (k : Nat) (s : State) : Prop :=
  ABase K C tbl base T B hb st s₀ s ∧
  (k < st → JAt K C base s K.P (zmul (hAccJ B K.w st K.J k) P) ∧
    JAt K C base s K.O (zmul (hAccT B K.w st K.J k) P) ∧ QOk K C base s)

/-- Round `i`: the doublings (below round `st - 1`), then its combs. -/
theorem roundB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) {s₀ : State}
    {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hi : i < st)
    {s : State} (I : BRounds K C P tbl base T B hb st s₀ (i + 1) s) :
    WP isa (K.roundB hb st i) s fun t => BRounds K C P tbl base T B hb st s₀ i t := by
  apply WP.of_syms
  unfold TCombCfg.roundB
  obtain ⟨Ib, Ia⟩ := I
  have hJ2 := h.J2
  obtain hP := h.hamb.onP
  obtain hI0 : WP isa (if i + 1 = st then .block [] else K.dblB) s fun v =>
      v.syms = s.syms → ABase K C tbl base T B hb st s₀ v ∧
        (i + 1 < st → JAt K C base v K.P (zmul (2 * hAccJ B K.w st K.J (i + 1)) P) ∧
          JAt K C base v K.O (zmul (2 * hAccT B K.w st K.J (i + 1)) P) ∧ QOk K C base v) := by
    by_cases hl : i + 1 = st
    · simp only [hl, ↓reduceIte]
      exact WP.block_nil fun _ => ⟨Ib, fun g => absurd g (by omega_using [hl])⟩
    · simp only [hl, ↓reduceIte]
      have hk : i + 1 < st := by omega_using [hl, hi]
      obtain ⟨jp, jr, qo⟩ := Ia hk
      refine WP.mono_syms (dblB_ok h hC hS.am3 hd Ib.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
        jp jr qo.1) fun v ⟨kv, uv, pv, rv, qv⟩ syv _ =>
          ⟨Ib.next h hd (kv.mono (by decide)) uv syv, fun _ => ⟨?_, ?_, qo.congr qv⟩⟩
      · rw [show 2 * hAccJ B K.w st K.J (i + 1) = hAccJ B K.w st K.J (i + 1) + hAccJ B K.w st K.J (i + 1) by
          omega_using [], ← hC.add_zmul hP]
        exact pv
      · rw [show 2 * hAccT B K.w st K.J (i + 1) = hAccT B K.w st K.J (i + 1) + hAccT B K.w st K.J (i + 1) by
          omega_using [], ← hC.add_zmul hP]
        exact rv
  refine WP.seq (WP.mono_syms hI0 fun v Iv syv => ?_)
  obtain ⟨Ivb, Iva⟩ := Iv syv
  refine WP.seq (wp_step (exec_li (by decide)) (WP.block_nil ?_))
  generalize hu : v.write .r31 (BitVec.ofNat 64 0) = u
  obtain ku : Kp [.r31] v u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain mu : u.mem = v.mem := by rw [← hu]; rfl
  obtain eu : ∀ p, PV K u.mem base p = PV K v.mem base p := fun p => by rw [mu]
  obtain I0 : BInv K C P tbl base T B hb st s₀ i 0 u := by
    refine ⟨Ivb.next h hd (ku.rk (by decide)) (by rw [mu]; exact Unch.refl _ _ _) (by rw [← hu]; rfl),
      by rw [← hu]; simp only [write_gpr, ite_true], fun g => ?_, fun g => ?_, fun g => absurd g (by decide)⟩
    · obtain hk : i + 1 < st := g.resolve_left (by decide)
      rw [Nat.zero_min, show hPre B K.w st i 0 = 0 by simp [hPre, isum], Int.add_zero]
      exact (Iva hk).1.congr (eu _)
    · obtain hk : i + 1 < st := g.resolve_right (by omega_using [hJ2])
      rw [ite_eq_right (by omega_using [hJ2]), Int.add_zero]
      exact (Iva hk).2.1.congr (eu _)
  refine WP.mono_syms (stepLoopB_ok h hC hS hd hi I0) fun w Iw _ _ => ?_
  obtain ⟨Iwb, -, Iwp, Iwr, Iwq⟩ := Iw
  refine ⟨Iwb, fun _ => ⟨?_, ?_, Iwq (by omega_using [hJ2])⟩⟩
  · obtain j := Iwp (.inl (by omega_using [hJ2]))
    rw [show 2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min K.J (K.J - 1)) = hAccJ B K.w st K.J i by
        rw [hAccJ_step hi, show min K.J (K.J - 1) = K.J - 1 by omega_using [hJ2]]
        omega_using []] at j
    exact j
  · obtain j := Iwr (.inr rfl)
    rw [ite_eq_left rfl, show 2 * hAccT B K.w st K.J (i + 1) + hDig B K.w st (K.J - 1) i = hAccT B K.w st K.J i by
        rw [hAccT_step hi]; omega_using []] at j
    exact j

/-- The rounds `k - 1` down to `0`. -/
theorem roundsB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) {s₀ : State}
    {base T : Addr} {B : Nat} (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    ∀ k, k ≤ st → ∀ {s : State}, BRounds K C P tbl base T B hb st s₀ k s →
      WP isa (K.roundsB hb st k) s fun t => BRounds K C P tbl base T B hb st s₀ 0 t
  | 0, _, _, I => WP.block_nil I
  | k + 1, hk, _, I => by
    rw [TCombCfg.roundsB]
    exact WP.seq (WP.mono (roundB_ok h hC hS hd (by omega_using [hk]) I) fun t It =>
      roundsB_ok h hC hS hd k (by omega_using [hk]) It)

private theorem b3_ne {f : CombForm} (h : f ≠ .m3) (b : Nat) : f.b3 b = 3 * b := by
  cases f
  · rfl
  · exact absurd rfl h
  · rfl

/-- Hamburg's signed comb with one Jacobian accumulator: `R = [hHi 0]P`, from
the `w st J` bits of `B` at `hb`, reduced, with only the registers of
`powClob` and the memory of `writes` changed, as `combH_ok`. -/
theorem combB_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) {s : State} {base T : Addr} {B : Nat}
    (hw : WsReg s base) (ht : TableMem s T (tableWords K C tbl)) (sym : s.syms K.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combB hb st (CombForm.ofA C.p C.a) bm) s fun t =>
      Rk powClob s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combB
  have hk3 := h.layout.point.k3
  have hk6 := h.layout.point.k6
  obtain ⟨h1, h2, he, hb3, ha, hq, hp, ho, h1000, -⟩ := lay_nums hk3 hk6
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have nowrap := hw.nowrap
  have hbE := h.bitsEnd
  -- The set-up: `a` and `3b` (`b` for `a = -3`) to the point functions' slots.
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  refine WP.seq (wp_append (WP.mono_syms (ladderSetup_ok hw h.layout.point) fun u₀ ⟨ku₀, ou₀, cp⟩ syu₀ => ?_))
  refine WP.mono_syms (formSetup_ok K h.layout (hw.of_kp ku₀) (CombForm.ofA C.p C.a) bmlt)
    fun u ⟨ku₁, ob, bv, bm'⟩ syu₁ => ?_
  obtain ku : Kp [.r4, .r11] s u := (ku₀.mono (by decide)).trans (ku₁.mono (by decide))
  obtain syu : u.syms = s.syms := by rw [syu₁, syu₀]
  obtain ou : Unch base (writes K) s.mem u.mem := by
    refine (ou₀.trans ob.unch).cover fun w hw' => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨_, by simp [writes], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(oAt K.L.M.n, 4096 - oAt K.L.M.n), by simp [writes], by dsimp only; omega_using [hb3, ha, hq, hp, ho],
        by dsimp only; omega_using [h1, h2, he, hb3, ha, hq, hp, ho]⟩
  obtain ua : wordsVal u.mem base (aAt K.L.M.n) K.L.M.n = wordsVal s.mem base K.L.S.a K.L.M.n := by
    rw [ob.wordsVal (.inl (by omega_using [he, hb3, ha])) (by omega_using [h1, h2, he, hb3, ha, nowrap]), cp.2.2.2.1]
  obtain ub : wordsVal u.mem base (b3At K.L.M.n) K.L.M.n =
      (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
    by_cases hf3 : CombForm.ofA C.p C.a = .m3
    · rw [bv hf3, hbm, hf3]; rfl
    · rw [bm' hf3, cp.2.2.2.2, coeffB, b3_ne hf3]
  obtain iu : HCurveInputs K C tbl base T B hb st u := by
    refine ⟨hw.of_kp ku, ht.unch (by rw [ku.rd, ku.wr]) ou (fun w hw' => by
        have := h.layout.bounded w hw'; omega_using [this]) hd, by rw [syu]; exact sym, ?_, ?_, ?_, ?_⟩
    · rw [ou.wordsVal (by
        intro r hr
        simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact (h.layout.negApart K.zero (by simp)).symm
        · exact .inl zlo) (by omega_using [h1, h2, he, hb3, ha, hq, hp, ho, zlo]), zero]
    · intro q hq'
      rw [ou.byte (fun w hw' => by
          rcases h.bitsApart w hw' with e | e
          · exact .inl (by omega_using [e, hq'])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq']), bits q hq']
    · rw [ua]; exact coeffA
    · exact ub
  obtain I₀ : BRounds K C P tbl base T B hb st s st u :=
    ⟨⟨iu, (ku.rk (by decide)), ou⟩, fun g => absurd g (Nat.lt_irrefl _)⟩
  refine WP.seq (WP.mono_syms (roundsB_ok h hC hS hd st (Nat.le_refl _) I₀) fun t ⟨Ib, Ia⟩ syt => ?_)
  obtain ⟨jp, jr, qo⟩ := Ia h.st1
  obtain hP := h.hamb.onP
  have hJ2 := h.J2
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  -- Neither accumulator is `O`.
  obtain hA0 : zmul (hAccJ B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_acc_ne (c := K.J - 2) hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd h.st1 hw1 hJ2
      hS.bound h.st1 (by omega_using [hJ2]) B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_assoc, ← hPre_succ, show K.J - 2 + 1 = K.J - 1 by omega_using [hJ2], Int.add_comm,
      Nat.zero_add, ← hAccJ_step h.st1] at e
  obtain hT0 : zmul (hAccT B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_top_ne (nc := K.J) hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd h.st1 hw1
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) h.st1 B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_comm, Nat.zero_add, ← hAccT_step h.st1] at e
  refine WP.mono_syms (sumB_ok h hC hd Ib.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) jp jr qo.1 hA0 hT0)
    fun t' ⟨kt, ut, rt⟩ _ _ => ⟨Ib.keep.trans (kt.mono (by decide)),
      (Ib.unch.trans (ut.cover h.layout.loop_cover)).cover fun w hw => ⟨w, by
        simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩, rt.1, ?_⟩
  rw [hHi_split (by omega_using [hJ2]), ← hC.add_zmul hP]
  exact rt.2

end

end VG.Proof.Weierstrass.PPC64LE.TCombA
