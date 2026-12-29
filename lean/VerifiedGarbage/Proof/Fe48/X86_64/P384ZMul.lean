module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Z
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ZSim

-- separate module: the product alone, which the doubling's kernel checks (`P384C6Z`) use only by its statement

/-!
# P-384 on x86-64 with AVX512_IFMA: the 512-bit product is a product

`mulZI` puts `a` in both halves and `b`'s limbs 0–3 and 4–7 in the two halves (`insZ`), runs the columns in both
halves at once, brings the high halves' columns down (`extZ`), and folds `Z₀ + 2^192 Z₁`.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Z

open VG VG.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.P384Z
open VG.Impl.Rsa.X86_64.CrtIfma (vreg)
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Fe48.X86_64.Halves (e5_fields)
open VG.Proof.Bignum.X86_64.Ifma (vi vreg_vi)
open VG.Spec.P384 (p)
open VG.Proof.Fe48.X86_64.P384N (U)

/-- A block of `EVEX.512` instructions runs to the instructions' results, one after another. -/
theorem wp_e5 (P : Par) : ∀ (l : List E5Op) (s : State),
    WP isa (.block (l.map .e5op)) s fun t => t = l.foldl (fun s o => o.exec s) s ∧ Vs P s t
  | [], s => WP.block_nil ⟨rfl, Vs.refl P s⟩
  | o :: l, s => by
    refine WP.block_cons_iff.2 ⟨o.exec s, rfl, WP.mono (wp_e5 P l (o.exec s)) fun t ⟨e, v⟩ => ⟨e, ?_⟩⟩
    obtain ⟨d, L, eL⟩ := e5_fields o s
    exact (eL ▸ vs_setVz P s d _ _ _ _).trans v

theorem vz_set4 (s : State) (d r : VReg) (a b c e : BitVec 128) {i : Nat} (hi : i < 4) :
    (s.setVz d a b c e).vz r i = if r = d then X86_64.pick4 a b c e i else s.vz r i :=
  vz_setVz s d r (X86_64.pick4 a b c e) hi

theorem vy_lanes (s : State) (r : VReg) : s.vy r = s.vz r 1 ++ s.vz r 0 := by
  rw [vz_lo s r (by decide : 0 < 2), vz_lo s r (by decide : 1 < 2)]
  exact (VG.Proof.Bignum.X86_64.Ifma.extract_cat _).symm

theorem ins_exec (s : State) (d a b : VReg) :
    (E5Op.vinserti64x4 d a b 1).exec s = s.setVz d (s.vz a 0) (s.vz a 1) (s.vz b 0) (s.vz b 1) := by
  show s.setVz d (insert64x4 (s.vz a) (s.vy b) 1 0) (insert64x4 (s.vz a) (s.vy b) 1 1)
    (insert64x4 (s.vz a) (s.vy b) 1 2) (insert64x4 (s.vz a) (s.vy b) 1 3) = _
  simp only [insert64x4, show (1 : BitVec 8).getLsbD 0 = true from rfl, ite_true, Nat.reduceLT, ite_false,
    Nat.reduceSub, ← vz_lo s b (by decide : 0 < 2), ← vz_lo s b (by decide : 1 < 2)]

theorem ext_exec (s : State) (d r : VReg) :
    (E5Op.vextracti64x4 d r 1).exec s = s.setVz d (s.vz r 2) (s.vz r 3) 0 0 := rfl

/-! ## Instructions that move lanes -/

/-- A lane: zero, or lane `i` of the register numbered `r`. -/
inductive Src
  | z
  | l (r i : Nat)
  deriving DecidableEq

/-- The lane `x` stands for in `s`. -/
def lane (s : State) : Src → BitVec 128
  | .z => 0
  | .l r i => s.vz (vreg r) i

/-- The register an instruction writes and where its four lanes come from. -/
def desc : E5Op → Option (Nat × List Src)
  | .vinserti64x4 d a b n => if n = 1 then some (vi d, [.l (vi a) 0, .l (vi a) 1, .l (vi b) 0, .l (vi b) 1]) else none
  | .vextracti64x4 d r n => if n = 1 then some (vi d, [.l (vi r) 2, .l (vi r) 3, .z, .z]) else none
  | _ => none

/-- A lane after an instruction that `desc` describes, as a lane before it. -/
def tr (x : Nat × List Src) : Src → Option Src
  | .z => some .z
  | .l q j => if j < 4 ∧ q < 32 then (if q = x.1 then x.2[j]? else some (.l q j)) else none

/-- Where lane `i` of register `r` comes from, after the instructions. -/
def fin : List E5Op → Src → Option Src
  | [], x => some x
  | o :: l, x => (desc o).bind fun d => (fin l x).bind (tr d)

theorem vreg_inj' : ∀ r < 32, ∀ k < 32, (vreg r = vreg k ↔ r = k) := by decide

theorem vreg_inj {r k : Nat} (hr : r < 32) (hk : k < 32) : vreg r = vreg k ↔ r = k := vreg_inj' r hr k hk

theorem vi_lt (r : VReg) : vi r < 32 := by cases r <;> rename_i r <;> cases r <;> decide

theorem desc_ok {o : E5Op} {x : Nat × List Src} (e : desc o = some x) (s : State) :
    o.exec s = s.setVz (vreg x.1) (lane s (x.2.getD 0 .z)) (lane s (x.2.getD 1 .z)) (lane s (x.2.getD 2 .z))
      (lane s (x.2.getD 3 .z)) ∧ x.1 < 32 ∧ x.2.length = 4 := by
  cases o <;> simp only [desc, reduceCtorEq] at e
  case vinserti64x4 d a b n =>
    split at e
    · cases e; subst n
      exact ⟨by rw [ins_exec]; simp only [lane, vreg_vi, List.getD_cons_zero, List.getD_cons_succ], vi_lt d, rfl⟩
    · cases e
  case vextracti64x4 d r n =>
    split at e
    · cases e; subst n
      exact ⟨by rw [ext_exec]; simp only [lane, vreg_vi, List.getD_cons_zero, List.getD_cons_succ], vi_lt d, rfl⟩
    · cases e

theorem tr_ok {x : Nat × List Src} {o : E5Op} (e : desc o = some x) (s : State) {a b : Src} (h : tr x a = some b) :
    lane (o.exec s) a = lane s b := by
  obtain ⟨e1, hd, hn⟩ := desc_ok e s
  cases a with
  | z => cases h; rfl
  | l q j =>
    simp only [tr] at h
    split at h
    · rename_i hj
      rw [lane, e1, vz_set4 _ _ _ _ _ _ _ hj.1]
      simp only [vreg_inj hj.2 hd]
      split at h
      · rename_i hq
        rw [ite_eq_left hq]
        obtain ⟨c0, c1, c2, c3, hc⟩ : ∃ c0 c1 c2 c3, x.2 = [c0, c1, c2, c3] := by
          match x.2, hn with | [c0, c1, c2, c3], _ => exact ⟨c0, c1, c2, c3, rfl⟩
        rw [hc] at h ⊢
        rcases VG.X86_64.cases4 hj.1 with rfl | rfl | rfl | rfl <;> cases h <;> rfl
      · rename_i hq
        rw [ite_eq_right hq]; cases h; rfl
    · cases h

theorem fin_ok : ∀ (l : List E5Op) (s : State) {a b : Src}, fin l a = some b →
    lane (l.foldl (fun s o => o.exec s) s) a = lane s b
  | [], s, a, b, h => by cases h; rfl
  | o :: l, s, a, b, h => by
    simp only [fin, Option.bind_eq_some_iff] at h
    obtain ⟨x, ex, c, ec, hc⟩ := h
    exact (fin_ok l (o.exec s) ec).trans (tr_ok ex s hc)

/-- `insZ`'s instructions. -/
def insOps : List E5Op :=
  (List.range 8).map (fun i => .vinserti64x4 (vreg i) (vreg i) (vreg i) 1) ++
  (List.range 4).map fun j => .vinserti64x4 (vreg (8 + j)) (vreg (8 + j)) (vreg (12 + j)) 1

theorem insZ_eq : insZ = insOps.map .e5op := rfl

/-- `extZ`'s instructions. -/
def extOps : List E5Op := (List.range 12).map fun k => .vextracti64x4 (vreg k) (vreg (16 + k)) 1

theorem extZ_eq : extZ = extOps.map .e5op := rfl

/-- Where half `h`'s register `r` comes from. -/
def src (h r : Nat) : Nat := if h = 1 ∧ 8 ≤ r then r + 4 else r

theorem ins_lanes (s : State) : ∀ r < 12, ∀ h < 2, ∀ j < 2,
    (insOps.foldl (fun s o => o.exec s) s).vz (vreg r) (2 * h + j) = s.vz (vreg (src h r)) j := by
  have H : ∀ r < 12, ∀ h < 2, ∀ j < 2, fin insOps (.l r (2 * h + j)) = some (.l (src h r) j) := by decide +kernel
  intro r hr h hh j hj
  exact fin_ok insOps s (H r hr h hh j hj)

theorem ext_lanes (s : State) :
    (∀ k < 12, ∀ j < 2, (extOps.foldl (fun s o => o.exec s) s).vz (vreg k) j = s.vz (vreg (16 + k)) (2 + j)) ∧
    ∀ k < 12, ∀ i < 4, (extOps.foldl (fun s o => o.exec s) s).vz (vreg (16 + k)) i = s.vz (vreg (16 + k)) i := by
  have H1 : ∀ k < 12, ∀ j < 2, fin extOps (.l k j) = some (.l (16 + k) (2 + j)) := by decide +kernel
  have H2 : ∀ k < 12, ∀ i < 4, fin extOps (.l (16 + k) i) = some (.l (16 + k) i) := by decide +kernel
  exact ⟨fun k hk j hj => fin_ok extOps s (H1 k hk j hj), fun k hk i hi => fin_ok extOps s (H2 k hk i hi)⟩

theorem env_v (s : State) (r k : Nat) : (envOf s).v r k = (qword256 (s.vy (vreg r)) k).toInt := rfl

/-! ## The halves' columns -/

/-- The constant the columns add. -/
def cS : Nat :=
  39151891105497968116133860303342512596029724011456048315455663256081458078769692088625397662927355229754472064339341

/-- The constant the fold adds. -/
def cT : Nat :=
  24800426168915677816832185136322807883179914123200397333214062064152314574472673395719359933683466921254835424669746

theorem val_zero (x V : Nat → Int) : val x V 0 = 1 := by unfold val; rfl

theorem ev_one (x V : Nat → Int) (c : Nat) : ev (val x V) [(0, c)] = c := by
  simp only [ev, val_zero, Int.mul_one, Int.add_zero]

theorem colB_bd : ∀ k < 12, ivO - 2 ^ 63 ≤ (ivO + colLo.getD k 0).toNat ∧ (ivO + colHi.getD k 0).toNat < ivO + 2 ^ 63 ∧
    ((ivO + colLo.getD k 0).toNat : Int) = ivO + colLo.getD k 0 ∧ ((ivO + colHi.getD k 0).toNat : Int) = ivO + colHi.getD k 0 := by
  unfold ivO; decide

theorem colB_one {s : State} (hc : Ctx parZ s) (hw : Within 12 0 (2 ^ 52 - 1) s) {j : Nat} (hj : j < 12) :
    WP isa (.block colsZY) s fun t => ∀ k < 4,
      colLo.getD j 0 ≤ (envOf t).v (16 + j) k ∧ (envOf t).v (16 + j) k ≤ colHi.getD j 0 := by
  obtain ⟨b1, b2, b3, b4⟩ := colB_bd j hj
  refine WP.mono (check_wp (by decide) hc hw.env (fun r hr => by simp at hr; omega) b1 b2 (colB_chk j hj))
    fun t ⟨_, _, h⟩ k hk => ?_
  have := (h k hk).2 (16 + j) List.mem_cons_self
  rw [b3, b4] at this
  omega

theorem colB_all {s : State} (hc : Ctx parZ s) (hw : Within 12 0 (2 ^ 52 - 1) s) : ∀ n, n ≤ 12 →
    WP isa (.block colsZY) s fun t => ∀ j < n, ∀ k < 4,
      colLo.getD j 0 ≤ (envOf t).v (16 + j) k ∧ (envOf t).v (16 + j) k ≤ colHi.getD j 0
  | 0, _ => WP.mono (colB_one hc hw (j := 0) (by decide)) fun _ _ j hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, hn => WP.mono (wp_and (colB_all hc hw n (by omega)) (colB_one hc hw (j := n) (by omega)))
      fun _ ⟨a, b⟩ j hj => if h : j < n then a j h else (show j = n by omega) ▸ b

/-- A half's columns: `Z ≡ a b - cS`, `a` in the registers from 0 and `b` in the four from 8. -/
theorem cols_half {s : State} (hc : Ctx parZ s) (hw : Within 12 0 (2 ^ 52 - 1) s) :
    WP isa (.block colsZY) s fun t => ∀ k < 4,
      (p : Int) ∣ numL (fun j => (envOf t).v (16 + j) k) 12 +
        ((p - 1 : Nat) : Int) * (numL (fun j => (envOf s).v (0 + j) k) 8 * numL (fun j => (envOf s).v (8 + j) k) 4) + cS ∧
      ∀ j < 12, colLo.getD j 0 ≤ (envOf t).v (16 + j) k ∧ (envOf t).v (16 + j) k ≤ colHi.getD j 0 := by
  have hR : ∀ r ∈ rg 16 12, r < 32 := by decide
  refine WP.mono (wp_and (check_wp (by unfold VG.Spec.P384.p; decide) hc hw.env hR (by unfold ivO; omega) (by unfold ivO; omega) cols_chk)
    (colB_all hc hw 12 (by decide))) fun t ⟨⟨_, _, h⟩, hb⟩ k hk => ⟨?_, fun j hj => hb j hj k hk⟩
  obtain ⟨⟨V, h1⟩, -⟩ := h k hk
  rw [ev_add, ev_one, mulR_ok _ (by decide) (by decide), show sumL [] _ (rg 16 12) = _ from sumL_rg _ 16 12,
    show sumL [] _ (rg 0 8) = _ from sumL_rg _ 0 8, show sumL [] _ (rg 8 4) = _ from sumL_rg _ 8 4] at h1
  rw [← Int.add_assoc] at h1
  exact h1

/-! ## The fold -/

theorem env_cols {s : State} (hB : ∀ j < 12, ∀ k < 4,
    (colLo.getD j 0 ≤ (envOf s).v j k ∧ (envOf s).v j k ≤ colHi.getD j 0) ∧
    (colLo.getD j 0 ≤ (envOf s).v (16 + j) k ∧ (envOf s).v (16 + j) k ≤ colHi.getD j 0)) :
    EnvOK s (bnds colL colH) := by
  have hm := (Within.env (N := 0) (lo := 0) (hi := 0) (s := s) fun r hr => absurd hr (Nat.not_lt_zero r)).m
  refine ⟨fun r k hk => ?_, hm⟩
  show colL r ≤ (envOf s).v r k ∧ (envOf s).v r k ≤ colH r
  unfold colL colH
  cases h1 : Nat.blt r 12 with
  | true =>
    simp only [Bool.cond_true]
    exact (hB r (Nat.blt_eq.mp h1) k hk).1
  | false =>
    have h1 : ¬ r < 12 := fun h => by rw [Nat.blt_eq.mpr h] at h1; cases h1
    cases h2 : (Nat.ble 16 r && Nat.blt r 28) with
    | true =>
      simp only [Bool.cond_true, Bool.cond_false]
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h2
      have := (hB (r - 16) (by omega) k hk).2
      rw [show 16 + (r - 16) = r by omega] at this
      exact this
    | false =>
      simp only [Bool.cond_false, env_v]
      generalize qword256 (s.vy (vreg r)) k = v
      have := BitVec.toInt_lt (x := v); have := BitVec.le_toInt (x := v)
      omega

theorem fold_half {s : State} (hc : Ctx parZ s) (hB : ∀ j < 12, ∀ k < 4,
    (colLo.getD j 0 ≤ (envOf s).v j k ∧ (envOf s).v j k ≤ colHi.getD j 0) ∧
    (colLo.getD j 0 ≤ (envOf s).v (16 + j) k ∧ (envOf s).v (16 + j) k ≤ colHi.getD j 0)) :
    WP isa (.block foldZI) s fun t => Vs parZ s t ∧ ∀ k < 4,
      (p : Int) ∣ numL (fun j => (envOf t).v (0 + j) k) 8 + ((p - 1 : Nat) : Int) * numL (fun j => (envOf s).v (16 + j) k) 12 +
        (((p - 1) * 2 ^ 192 : Nat) : Int) * numL (fun j => (envOf s).v (0 + j) k) 12 + cT ∧
      ∀ j < 8, 0 ≤ (envOf t).v (0 + j) k ∧ (envOf t).v (0 + j) k ≤ U := by
  have hR : ∀ r ∈ rg 0 8, r < 32 := by decide
  refine WP.mono (check_wp (by unfold VG.Spec.P384.p; decide) hc (env_cols hB) hR (by unfold ivO; omega)
    (by unfold ivO U; omega) fold_chk) fun t ⟨_, hs, h⟩ => ⟨hs.vs hc.small, fun k hk => ⟨?_, fun j hj => ?_⟩⟩
  · obtain ⟨⟨V, h1⟩, -⟩ := h k hk
    rw [ev_add, ev_add, ev_one, linR_ok _ (by decide), linR_ok _ (by decide),
      show sumL [] _ (rg 16 12) = _ from sumL_rg _ 16 12, show sumL [] _ (rg 0 12) = _ from sumL_rg _ 0 12,
      show sumL [] _ (rg 0 8) = _ from sumL_rg _ 0 8] at h1
    rw [← Int.add_assoc, ← Int.add_assoc] at h1
    exact h1
  · have := (h k hk).2 (0 + j) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    unfold ivO at this
    constructor <;> omega

/-! ## The product -/

theorem B_split (f : Nat → Int) : numL f 8 = numL f 4 + 2 ^ 192 * numL (fun j => f (4 + j)) 4 := by
  have e8 : numL f 8 = f 0 + 2 ^ 48 * (f 1 + 2 ^ 48 * (f 2 + 2 ^ 48 * (f 3 + 2 ^ 48 * (f 4 + 2 ^ 48 * (f 5 +
    2 ^ 48 * (f 6 + 2 ^ 48 * (f 7 + 2 ^ 48 * 0))))))) := rfl
  have e4 (g : Nat → Int) : numL g 4 = g 0 + 2 ^ 48 * (g 1 + 2 ^ 48 * (g 2 + 2 ^ 48 * (g 3 + 2 ^ 48 * 0))) := rfl
  rw [e8, e4, e4]
  grind

theorem alg_K : ((p : Int) * 245760403601991646859048140293008737636993795168215563413826405485722385148022677276894358986681183887722189811654674940738835918158624241396701151617254987642480515419786060 =
    ((p : Int) - 1) * cS * (1 + 2 ^ 192) - cT) := by
  unfold VG.Spec.P384.p cS cT; decide

theorem alg {o Z0 Z1 A B0 B1 : Int} (h0 : (p : Int) ∣ Z0 + ((p - 1 : Nat) : Int) * (A * B0) + cS)
    (h1 : (p : Int) ∣ Z1 + ((p - 1 : Nat) : Int) * (A * B1) + cS)
    (hf : (p : Int) ∣ o + ((p - 1 : Nat) : Int) * Z0 + (((p - 1) * 2 ^ 192 : Nat) : Int) * Z1 + cT) :
    (p : Int) ∣ o + ((p - 1 : Nat) : Int) * (A * (B0 + 2 ^ 192 * B1)) := by
  have hp : 1 ≤ p := by unfold VG.Spec.P384.p; decide
  have K := alg_K
  rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_sub hp] at hf
  rw [Int.natCast_sub hp] at h0 h1 ⊢
  generalize (p : Int) = P at *
  generalize ((cS : Nat) : Int) = S at *
  generalize ((cT : Nat) : Int) = T at *
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  obtain ⟨c, hc⟩ := hf
  exact ⟨c - (P - 1) * (a + 2 ^ 192 * b) + (P - 1) * (A * (B0 + 2 ^ 192 * B1)) +
    245760403601991646859048140293008737636993795168215563413826405485722385148022677276894358986681183887722189811654674940738835918158624241396701151617254987642480515419786060, by grind⟩

theorem numL_congr {f g : Nat → Int} {n : Nat} (h : ∀ j < n, f j = g j) : numL f n = numL g n :=
  sumL_congr fun j hj => h j (List.mem_range.1 hj)

theorem src_lt : ∀ h < 2, ∀ r < 12, src h r < 16 := by decide

/-- `mulZI` multiplies `ymm0`–`ymm7` by `ymm8`–`ymm15`, limbs below `2^52`, into `ymm0`–`ymm7`, limbs in `[0, U]`. -/
theorem mulZ_ok {s₀ : State} (hc : Ctx parZ s₀) (hw : Within 16 0 (2 ^ 52 - 1) s₀) :
    WP isa (.block mulZI) s₀ fun s => Vs parZ s₀ s ∧ ∀ k < 4,
      ofI p (nR 8 s 0 k) = ofI p (nR 8 s₀ 0 k) * ofI p (nR 8 s₀ 8 k) ∧
      ∀ j < 8, 0 ≤ (envOf s).v (0 + j) k ∧ (envOf s).v (0 + j) k ≤ U := by
  have hcst : 4 ≤ parZ.cst.length := by decide +kernel
  have hok : colsZY.all okZ = true := by decide +kernel
  unfold mulZI
  rw [insZ_eq, List.append_assoc, List.append_assoc]
  refine WP.block_append_iff.2 (WP.mono (wp_e5 parZ insOps s₀) fun s₁ ⟨e1, v1⟩ => ?_)
  have hI : ∀ h < 2, ∀ r < 12, ∀ k, (envOf (zv h s₁)).v r k = (envOf s₀).v (src h r) k := by
    intro h hh r hr k
    have a0 := ins_lanes s₀ r hr h hh 0 (by decide)
    rw [Nat.add_zero] at a0
    rw [env_v, env_v, zv_vy, e1, ins_lanes s₀ r hr h hh 1 (by decide), a0, ← vy_lanes]
  have hW (h : Nat) (hh : h < 2) : Within 12 0 (2 ^ 52 - 1) (zv h s₁) := fun r hr k hk => by
    rw [hI h hh r hr]; exact hw _ (src_lt h hh r hr) k hk
  have hC (h : Nat) : Ctx parZ (zv h s₁) := hc.vs hcst (v1.trans (vs_zv parZ s₁))
  refine WP.block_append_iff.2 (WP.mono (zsim (P := parZ) hok fun h hh => cols_half (hC h) (hW h hh))
    fun s₂ ⟨v2, q⟩ => ?_)
  rw [extZ_eq]
  refine WP.block_append_iff.2 (WP.mono (wp_e5 parZ extOps s₂) fun s₃ ⟨e3, v3⟩ => ?_)
  obtain ⟨x1, x2⟩ := ext_lanes s₂
  have hE1 : ∀ r < 12, ∀ k, (envOf s₃).v r k = (envOf (zv 1 s₂)).v (16 + r) k := by
    intro r hr k
    rw [env_v, env_v, zv_vy, vy_lanes s₃, e3, x1 r hr 1 (by decide), x1 r hr 0 (by decide)]
  have hE0 : ∀ r < 12, ∀ k, (envOf s₃).v (16 + r) k = (envOf (zv 0 s₂)).v (16 + r) k := by
    intro r hr k
    rw [env_v, env_v, zv_vy, vy_lanes s₃, e3, x2 r hr 1 (by decide), x2 r hr 0 (by decide)]
  have hC3 : Ctx parZ s₃ := hc.vs hcst ((v1.trans v2).trans v3)
  have hB : ∀ j < 12, ∀ k < 4,
      (colLo.getD j 0 ≤ (envOf s₃).v j k ∧ (envOf s₃).v j k ≤ colHi.getD j 0) ∧
      (colLo.getD j 0 ≤ (envOf s₃).v (16 + j) k ∧ (envOf s₃).v (16 + j) k ≤ colHi.getD j 0) := fun j hj k hk => by
    rw [hE1 j hj, hE0 j hj]
    exact ⟨((q 1 (by decide)) k hk).2 j hj, ((q 0 (by decide)) k hk).2 j hj⟩
  refine WP.mono (fold_half hC3 hB) fun s ⟨v4, hf⟩ => ⟨((v1.trans v2).trans v3).trans v4, fun k hk => ⟨?_, (hf k hk).2⟩⟩
  have d0 := ((q 0 (by decide)) k hk).1
  have d1 := ((q 1 (by decide)) k hk).1
  have f1 := (hf k hk).1
  have eA (h : Nat) (hh : h < 2) : numL (fun j => (envOf (zv h s₁)).v (0 + j) k) 8 = nR 8 s₀ 0 k :=
    numL_congr fun j hj => by rw [hI h hh _ (by omega)]; unfold src; split <;> first | rfl | omega
  have eB0 : numL (fun j => (envOf (zv 0 s₁)).v (8 + j) k) 4 = numL (fun j => (envOf s₀).v (8 + j) k) 4 :=
    numL_congr fun j hj => by rw [hI 0 (by decide) _ (by omega)]; rfl
  have eB1 : numL (fun j => (envOf (zv 1 s₁)).v (8 + j) k) 4 = numL (fun j => (envOf s₀).v (8 + (4 + j)) k) 4 :=
    numL_congr fun j hj => by
      rw [hI 1 (by decide) _ (by omega)]; unfold src; rw [ite_eq_left (show 1 = 1 ∧ 8 ≤ 8 + j from ⟨rfl, by omega⟩), show 8 + j + 4 = 8 + (4 + j) by omega]
  have eZ0 : numL (fun j => (envOf s₃).v (16 + j) k) 12 = numL (fun j => (envOf (zv 0 s₂)).v (16 + j) k) 12 :=
    numL_congr fun j hj => hE0 j hj k
  have eZ1 : numL (fun j => (envOf s₃).v (0 + j) k) 12 = numL (fun j => (envOf (zv 1 s₂)).v (16 + j) k) 12 :=
    numL_congr fun j hj => by rw [Nat.zero_add]; exact hE1 j hj k
  rw [eA 0 (by decide), eB0] at d0
  rw [eA 1 (by decide), eB1] at d1
  rw [eZ0, eZ1] at f1
  have := alg d0 d1 f1
  rw [← B_split (fun j => (envOf s₀).v (8 + j) k)] at this
  exact (ofI_dvd this).trans (ofI_mul _ _)

theorem sqrZ_chk : check parZ p (bd 8 0 (-2 ^ 63)) (bd 8 (2 ^ 51 - 1) (2 ^ 63 - 1))
    (mulR (p - 1) (wds 8) (wds 8) (rg 0 8) (rg 0 8)) (wds 8) (rg 0 8) ivO (ivO + U) VG.Impl.Fe48.X86_64.P384N.sqrNI = some () := by
  decide +kernel

open VG.Proof.Fe48.X86_64.P384N in
/-- `mulZI` and `sqrNI`, as `prodsC` has `mulNI` and `sqrNI`, with the 512-bit products' constants. -/
theorem prodsZ {zs0 : List (Nat × Nat)} (hs : SubZ zs0 zN) : ProdsS { parZ with zs := zs0 } p 8 8 U 7 14 0 zN VG.Impl.Fe48.X86_64.P384N.sqrNI mulZI := by
  have hw : ∀ z ∈ zN, z.1 + z.2 < 2 ^ 62 := by decide
  have hcst : 4 ≤ kwLitZ.length := by decide +kernel
  refine ⟨hcst, fun {s₀} hc {K x} hA hH => ?_, fun {s₀} hc {K x} hA hH => ?_⟩
  · have hc' := hc.zs hs hw
    have hX (k : Nat) (hk : k < 4) := fac_bd (o := 0) (B := 2 ^ 51 - 1) hA hH hk (by rw [ite_eq_left hk]) (by unfold U; omega)
    have w1 : Within 8 0 (2 ^ 51 - 1) s₀ := fun r hr k hk => by
      have := (hX k hk).1 r hr
      rw [Nat.zero_add, Nat.mod_eq_of_lt hk] at this
      exact this
    refine WP.mono (prod_ok (hc'.vs hcst (Vs.refl _ _)) w1 (by omega) (by unfold ivO; omega) (by unfold ivO U; omega) sqrZ_chk)
      fun s ⟨v, h2⟩ => ?_
    refine ⟨v.mono hs, holds_prodS v hA hH fun k hk => (hdS_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
    · have := (h2 k hk).2 j hj
      unfold ivO at this
      rw [Int.one_mul, Int.zero_mul]
      constructor <;> omega
    · have e := (hX k hk).2
      rw [Nat.mod_eq_of_lt hk] at e
      rw [(h2 k hk).1, e]
  · have hc' := hc.zs hs hw
    have hX (i : Nat) (hi : i < 8) := fac_bd (o := if i < 4 then 0 else 8) (B := 2 ^ 52 - 1) hA hH hi rfl (by unfold U; omega)
    have w1 : Within 16 0 (2 ^ 52 - 1) s₀ := fun r hr k hk => by
      by_cases h8 : r < 8
      · have := (hX k (by omega)).1 r h8
        rw [ite_eq_left hk, Nat.zero_add, Nat.mod_eq_of_lt hk] at this
        exact this
      · have := (hX (4 + k) (by omega)).1 (r - 8) (by omega)
        rw [ite_eq_right (by omega), show (4 + k) % 4 = k by omega, show 8 + (r - 8) = r by omega] at this
        exact this
    refine WP.mono (mulZ_ok hc' w1) fun s ⟨v, h2⟩ => ?_
    refine ⟨v.mono hs, holds_prodS v hA hH fun k hk => (hdS_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
    · have := (h2 k hk).2 j hj
      rw [Int.one_mul, Int.zero_mul]
      constructor <;> omega
    · have e := (hX k (by omega)).2
      rw [ite_eq_left hk, Nat.mod_eq_of_lt hk] at e
      have e' := (hX (4 + k) (by omega)).2
      rw [ite_eq_right (by omega), show (4 + k) % 4 = k by omega] at e'
      rw [(h2 k hk).1, e, e']

theorem kwLitZ_eq : kwLitZ = wordsZ := by decide +kernel

end VG.Proof.Fe48.X86_64.P384Z
