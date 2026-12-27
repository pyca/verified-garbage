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
their `O` for the top combs. Each comb but the first of each is
added in place by the incomplete mixed addition, both are doubled in place
between rounds, and at the end one complete addition sums them. Here are the
in-place calls (`callW4_ok`), the copies (`copy4_ok`) and what the
accumulators hold (`JAt`, `HAt`, `QAt`).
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
working space at `r3`, for formulas writing `O` and `P`. -/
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

/-- The entry, affine. -/
theorem entry_affine (hC : Law C) {s : State} {base : Addr} {E : Point C}
    (pq : Rep C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z) E)
    (zq : tmv C K.L.M.n base s K.Q.z = 1) :
    E = .affine (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) := by
  rw [zq] at pq; exact Rep.eq_affine hC pq

end

/-! ## The additions and doublings in place -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- The bounds a call reads, from `P`'s and `Q`'s and the inputs'. -/
theorem bounds8 (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) (lp : PLt K C base s.mem K.P) (lq : PLt K C base s.mem K.Q) :
    ∀ x ∈ rIds, wordsVal s.mem base (enc K.L.M.n false x) K.L.M.n < C.p :=
  rIds_lt_of false (by
    simpa only [TCombCfg.P, TCombCfg.Q, ptAt, h.layout.qAt, Bool.false_eq_true, ↓reduceIte] using
      callBounds iv lp lq)

end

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

end

end VG.Proof.Weierstrass.PPC64LE.TCombA
