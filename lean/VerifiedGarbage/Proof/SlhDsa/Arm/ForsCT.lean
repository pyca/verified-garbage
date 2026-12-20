module

public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsMain
public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsTaint
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.Call
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsCT
import VerifiedGarbage.Proof.Framework.Arm.Taint
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7: `forsSign`, verified

As `levels` and `wotsLeaves4` (`LevelsCT.lean`, `WotsCT.lean`): two runs of
`forsSign` from states of its precondition that agree on its public data
(`scratch`, `sig` and `sp`; not `kp`, the seeds or the digest) leak the same
trace (`fors_ct`). Each run's state satisfies, at every point of the code,
the invariants its correctness proof uses (`ForsLeaves` to `ForsMain`), at
the same tree `t`, subtree `u` and leaf `j`, so two runs agree on the
registers that address memory and count the loops (`r4`, `r7` to `r11`, but
`r6`, the tree's index); the blocks are constant time by the taint analysis
from those registers (`ForsTaint`); the calls of `thash4` and `levels` by
their contracts (`RelCT.call`), whose preconditions each run's invariants
give (`acall_rel`, `VerifyBase.tcall_ct`, `lv_rel`); and the loops'
conditions, the Z flag, agree since each run's counters are the same. Then
`Verified` (`fors_verified`), a call of it (`forscall_ok`, by
`WP.callCalls`), and what the cleanup of its callers needs: it has no frames
(`fors_noFrames`) and calls nothing indirectly (`fors_codeOk`), given the
same of `thash4`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Fors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout thashCall thashArgs)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Arm.Scrub (CodeOk)

/-! ## Two runs -/

/-- Code the taint analysis proves constant time from the registers `rs`. -/
theorem taintF {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r) (h : Ck rs c) : RelCT isa P c fun _ _ => True := by
  obtain ⟨hc, h⟩ := h
  exact RelCT.taint (A := taint) (Taint.ofRegs rs) (fun x y hp => Taint.agree_ofRegs (hr x y hp)) h

/-- A relation proved for each pair of related states. -/
theorem relPt {P Q : State → State → Prop} {c : Prog isa}
    (h : ∀ a b, P a b → RelCT isa (fun x y => x = a ∧ y = b) c Q) : RelCT isa P c Q :=
  fun s₁ s₂ _ _ _ _ hp e₁ e₂ => h s₁ s₂ hp _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂

theorem agSub {a b : State} {rs rs' : List Reg} (h : ∀ r ∈ rs', a.gpr r = b.gpr r) (hs : rs ⊆ rs') :
    ∀ r ∈ rs, a.gpr r = b.gpr r := fun r hr => h r (hs hr)

section
variable {p : Params} {σ₁ σ₂ : State} {S SG : BitVec 32} {KP₁ KP₂ : Nat} {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte}

/-- The registers two runs agree on, in the leaves. -/
abbrev lrPub : List Reg := [.r4, .r7, .r8, .r9, .r10, .r11]

theorem lr_ag {hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁} {hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂} {t u j : Nat}
    {a b : State} (h₁ : LR hE₁ t u j a) (h₂ : LR hE₂ t u j b) : ∀ r ∈ lrPub, a.gpr r = b.gpr r := by
  intro r hr
  simp only [lrPub, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h₁.base.r4, h₂.base.r4]
  · rw [h₁.r7, h₂.r7]
  · rw [h₁.r8, h₂.r8]
  · rw [h₁.r9, h₂.r9]
  · rw [h₁.r10, h₂.r10]
  · rw [h₁.r11, h₂.r11]

theorem si_ag {hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁} {hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂} {t u : Nat}
    {x₀ y₀ a b : State} (h₁ : SI hE₁ t u x₀ a) (h₂ : SI hE₂ t u y₀ b) :
    ∀ r ∈ [Reg.r4, .r7, .r8, .r9, .r11], a.gpr r = b.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [h₁.base.r4, h₂.base.r4]
  · rw [h₁.r7, h₂.r7]
  · rw [h₁.r8, h₂.r8]
  · rw [h₁.r9, h₂.r9]
  · rw [h₁.r11, h₂.r11]

theorem tr_ag {hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁} {hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂} {t : Nat}
    {a b : State} (h₁ : TR hE₁ t a) (h₂ : TR hE₂ t b) : ∀ r ∈ [Reg.r4, .r7, .r8, .r11], a.gpr r = b.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [h₁.base.r4, h₂.base.r4]
  · rw [h₁.r7, h₂.r7]
  · rw [h₁.r8, h₂.r8]
  · rw [h₁.r11, h₂.r11]

theorem tl_ag {hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁} {hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂} {t : Nat}
    {a b : State} (h₁ : TL hE₁ t a) (h₂ : TL hE₂ t b) : ∀ r ∈ [Reg.r4, .r7, .r8, .r11], a.gpr r = b.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [h₁.base.r4, h₂.base.r4]
  · rw [h₁.r7, h₂.r7]
  · rw [h₁.r8, h₂.r8]
  · rw [h₁.r11, h₂.r11]

theorem base_ag {hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁} {hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂}
    {a b : State} (h₁ : Base hE₁ a) (h₂ : Base hE₂ b) : ∀ r ∈ [Reg.r4], a.gpr r = b.gpr r := by
  intro r hr
  rw [List.mem_singleton.mp hr, h₁.r4, h₂.r4]

/-! ## The calls of `thash4` and `levels` in two runs -/

/-- A call of `thash4` on the lanes `A`, in two runs each with `Base`. -/
theorem acall_rel (hP : FP p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (name : String)
    {P : State → State → Prop} (hB : ∀ a b, P a b → Base hE₁ a ∧ Base hE₂ b) :
    RelCT isa P (thashCall name T.code Layout.oA Layout.strideA (2 * p.n + 32)) fun _ _ => True := by
  have hn := hP.n32
  have h8 := hP.vp.n
  unfold thashCall
  refine RelCT.seq (RelCT.mono (RelCT.wp
      (F₁ := fun u => Base hE₁ u ∧ Wots4.T4Args u S Layout.oA Layout.strideA (2 * p.n + 32))
      (F₂ := fun u => Base hE₂ u ∧ Wots4.T4Args u S Layout.oA Layout.strideA (2 * p.n + 32))
      (relNoMem (noMem_args _ _ _ _)) fun a b h =>
        ⟨WP.mono (targs_ok hE₁ (hB a b h).1) fun _ h' => ⟨h'.1, h'.2.2.2⟩,
          WP.mono (targs_ok hE₂ (hB a b h).2) fun _ h' => ⟨h'.1, h'.2.2.2⟩⟩) (fun _ _ h => h)
      fun _ _ h => h.2) ?_
  refine RelCT.call T.verified.1 T.verified.2.1 [] (Wots4.t4wr S Layout.oA Layout.strideA)
    fun a b ⟨⟨b₁, u₁⟩, ⟨b₂, u₂⟩⟩ => ?_
  have c₁ := Wots4.t4cov (hE₁.scr_mem b₁.wr) (o := Layout.oA) (st := Layout.strideA) (by decide)
  have c₂ := Wots4.t4cov (hE₂.scr_mem b₂.wr) (o := Layout.oA) (st := Layout.strideA) (by decide)
  have pre : ∀ {u : State}, Wots4.T4Args u S Layout.oA Layout.strideA (2 * p.n + 32) →
      (thash4Contract (famOf p) p.n).pre (u.callEntry.withRegions [] (Wots4.t4wr S Layout.oA Layout.strideA)) :=
    fun hu => Wots4.t4pre hE₁.scr_fit (by decide) (by decide) hu (by omega_using []) (by omega_using [h8])
      (by simp only [Layout.strideA]; omega_using [hn]) (by simp only [Layout.strideA]; omega_using [hn])
      hP.vp.fam.lenF
  refine ⟨pre u₁, pre u₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, c₁.1, c₁.2, c₂.1, c₂.2⟩
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), u₁.r0, u₂.r0]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), u₁.r1, u₂.r1]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), u₁.r2, u₂.r2]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), u₁.r3, u₂.r3]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), u₁.r4, u₂.r4]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [b₁.sp, b₂.sp, hsp]

/-- The regions a call of `levels` is given: `scratch`, and the `h` nodes of
the authentication path at `sig + o`. -/
abbrev lwr (p : Params) (S SG : BitVec 32) (o h : Nat) : List Region :=
  [⟨State.addr S, scratchLen⟩, ⟨at' SG o, h * p.n⟩]

end

section
variable {p : Params} {σ : State} {S SG : BitVec 32} {KP : Nat} {pk a16 sk : List Byte}

/-- The arguments of a call of `levels` from `count = 2^h` nodes, at the
height `z₀`, the path at `sig + o`. -/
structure LvA (hE : Entry p σ S SG KP pk a16 sk) (h z₀ o : Nat) (u : State) : Prop where
  base : Base hE u
  hh : 1 ≤ h
  hz : z₀ + h ≤ 14
  hc : (2 ^ h + 8) * p.n ≤ 32 * Layout.nodeSlots
  hO : o + h * p.n ≤ p.forsSigLen
  ho : o < p.forsSigLen
  r0 : u.gpr .r0 = S
  r1 : u.gpr .r1 = BitVec.ofNat 32 (2 ^ h)
  r2 : u.gpr .r2 = BitVec.ofNat 32 z₀
  r3 : u.gpr .r3 = SG + BitVec.ofNat 32 o
  v0 : (varAt u.mem S 3 0).toNat < 2 ^ 24
  v1 : (varAt u.mem S 3 1).toNat < 2 ^ 24
  v4 : (varAt u.mem S 3 4).toNat < 2 ^ 31

/-- `levels`' precondition at the entry of its call, and its regions in the caller's. -/
theorem lvpre (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {h z₀ o : Nat} {u : State} (l : LvA hE h z₀ o u) :
    (levelsContract p).pre (u.callEntry.withRegions [] (lwr p S SG o h)) ∧
      Covers ([] ++ lwr p S SG o h) (u.rd ++ u.wr) ∧ Covers (lwr p S SG o h) u.wr := by
  have hsf := hE.sig_fit
  have hh := l.hh
  have hz := l.hz
  have hO := l.hO
  have ho := l.ho
  have hp32 : 2 ^ h < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega_using [hz])
  have cw : Covers (lwr p S SG o h) u.wr := Covers.pair (Covers.of_mem fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hE.scr_mem l.base.wr)
    (Covers.one (hE.inSig l.base.wr hO (Nat.mul_pos (by omega_using [hh]) (by have := hP.n16; omega_using [this]))))
  refine ⟨?_, Covers.right (by simpa using cw), cw⟩
  generalize hwr : lwr p S SG o h = wr
  generalize he : u.callEntry.withRegions [] wr = e
  have g0 : e.gpr .r0 = S := by rw [← he, Wots4.ce_gpr _ _ (by decide), l.r0]
  have g1 : e.gpr .r1 = BitVec.ofNat 32 (2 ^ h) := by rw [← he, Wots4.ce_gpr _ _ (by decide), l.r1]
  have g2 : e.gpr .r2 = BitVec.ofNat 32 z₀ := by rw [← he, Wots4.ce_gpr _ _ (by decide), l.r2]
  have g3 : e.gpr .r3 = SG + BitVec.ofNat 32 o := by rw [← he, Wots4.ce_gpr _ _ (by decide), l.r3]
  have a3 : State.addr (SG + BitVec.ofNat 32 o) = at' SG o := by
    have := hE.sig_at (d := 0) ho; rwa [Nat.add_zero, at0] at this
  have em : e.mem = u.mem := by rw [← he]; rfl
  have hhs : heightsOf e = h := by
    show (e.gpr .r1).toNat.log2 = h
    rw [g1, Wots4.toNat_small hp32, Nat.log2_two_pow]
  refine ⟨?_, ⟨pk, a16, by rw [g0, em]; exact l.base.env⟩, by rw [hhs]; exact hh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hhs, g0, g3, a3]
    refine ⟨by rw [← he]; rfl, by rw [← he, ← hwr]; rfl, by
        show S.toNat + scratchLen ≤ _; have := hE.scr_fit; simpa [scratchLen] using this,
      ?_, ?_, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
    · show (at' SG o).toNat + h * p.n ≤ 2 ^ 32
      rw [← a3, Wots4.addr_toNat, hE.sig_toNat ho]; omega_using [hO, hsf]
    · have := hE.dsig (o := o) (l := h * p.n) (a := 0) (m := Layout.oSigTmp) hO (by omega_using [])
      rwa [at0] at this
  · rw [g2, hhs, Wots4.toNat_small (by omega_using [hz])]; exact hz
  · rw [hhs, g1, Wots4.toNat_small hp32]
  · rw [g1, Wots4.toNat_small hp32]; exact l.hc
  · rw [g0, em]; exact l.v0
  · rw [g0, em]; exact l.v1
  · rw [g0, em]; exact l.v4

/-- The arguments of `levels` over a subtree's leaves. -/
theorem sa_lva (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t u : Nat} (ht : t < p.k)
    (hu : u < 2 ^ (p.a - sh p.a)) {x y : State} (ha : SA hE t u x y) : LvA hE (sh p.a) 0 (t * tsl p + p.n) y := by
  have hn32 := hP.n32
  have hs := hP.pow_s
  have hsa := hP.sa
  have hs6 := hP.s6
  have hs9 := hP.s9
  have hpa := hP.pow_a
  have hka := hP.ka
  have hpart := part_in (p := p) (o := p.n) (l := sh p.a * p.n) ht (by
    simp only [tsl]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hsa) _)
  have hb1 := leaf_bound hP hu (j := 0) (by have := hP.pow_s64; omega_using [this])
  have hbX := lX_bound hP ht hu (j := 0) (by have := hP.pow_s64; omega_using [this])
  have hI : ixOf σ S p t < 2 ^ p.a := VerifyFors.ix_lt p σ.mem S t
  have hc : (2 ^ sh p.a + 8) * p.n ≤ 32 * Layout.nodeSlots := by
    have := Nat.mul_le_mul (show 2 ^ sh p.a + 8 ≤ 520 by omega_using [hs]) hn32
    simp only [Layout.nodeSlots]; omega_using [this]
  exact ⟨ha.base, by omega_using [hs6], by omega_using [hs9], hc, by omega_using [hpart], lt_part hP hpart,
    ha.r0, ha.r1, ha.r2, ha.r3,
    by rw [ha.v0, Wots4.toNat_small (by omega_using [hb1, hpa])]; omega_using [hb1, hpa],
    by rw [ha.v1, Wots4.toNat_small (by omega_using [hbX, hka])]; omega_using [hbX, hka],
    by rw [ha.v4, Wots4.toNat_small (by omega_using [hI, hpa])]; omega_using [hI, hpa]⟩

/-- The arguments of `levels` over the subtree roots. -/
theorem ta_lva (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t : Nat} (ht : t < p.k) (hsa : sh p.a < p.a)
    {x y : State} (ha : TA hE t x y) :
    LvA hE (p.a - sh p.a) (sh p.a) (t * tsl p + p.n + sh p.a * p.n) y := by
  have hn32 := hP.n32
  have ha14 := hP.a14
  have hpa := hP.pow_a
  have hka := hP.ka
  have hpas := hP.pow_as
  have hI : ixOf σ S p t < 2 ^ p.a := VerifyFors.ix_lt p σ.mem S t
  have hta : t * 2 ^ p.a < 2 ^ 19 := by
    have := Nat.mul_le_mul_right (2 ^ p.a) (show t + 1 ≤ p.k by omega_using [ht]); rw [Nat.succ_mul] at this
    have h2 := Nat.two_pow_pos p.a
    omega_using [this, hka, h2]
  have hpart : t * tsl p + p.n + sh p.a * p.n + (p.a - sh p.a) * p.n ≤ p.forsSigLen := by
    have e : sh p.a * p.n + (p.a - sh p.a) * p.n = p.a * p.n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hP.sa]
    have := part_in (p := p) (o := p.n + sh p.a * p.n) (l := (p.a - sh p.a) * p.n) ht (by
      simp only [tsl]; rw [Nat.add_mul, Nat.one_mul]; omega_using [e])
    omega_using [this]
  have hc : (2 ^ (p.a - sh p.a) + 8) * p.n ≤ 32 * Layout.nodeSlots := by
    have := Nat.mul_le_mul (show 2 ^ (p.a - sh p.a) + 8 ≤ 520 by omega_using [hpas]) hn32
    simp only [Layout.nodeSlots]; omega_using [this]
  have hpos := Nat.mul_pos (show 0 < p.a - sh p.a by omega_using [hsa])
    (show 0 < p.n by have := hP.n16; omega_using [this])
  exact ⟨ha.tr.base, by omega_using [hsa], by omega_using [hsa, ha14], hc, by omega_using [hpart],
    by omega_using [hpart, hpos], ha.r0, ha.r1, ha.r2, ha.r3, by rw [ha.v0]; decide,
    by rw [ha.v1, Wots4.toNat_small (a := t * 2 ^ p.a) (by omega_using [hta])]; omega_using [hta],
    by rw [ha.v4, Wots4.toNat_small (a := ixOf σ S p t) (by omega_using [hI, hpa])]; omega_using [hI, hpa]⟩

end

section
variable {p : Params} {σ₁ σ₂ : State} {S SG : BitVec 32} {KP₁ KP₂ : Nat} {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte}

/-- A call of `levels` in two runs, each with its arguments. -/
theorem lv_rel (hP : FP p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (t4name ln : String) {h z₀ o : Nat}
    {P : State → State → Prop} (hB : ∀ a b, P a b → LvA hE₁ h z₀ o a ∧ LvA hE₂ h z₀ o b) :
    RelCT isa P (.call ln (Impl.SlhDsa.Arm.Tree.levels ⟨p.n, p.len⟩ t4name T.code)) fun _ _ => True := by
  have hV := Levels.levels_verified hP.vp.nn T hP.vp.fam t4name
  refine RelCT.call hV.1 hV.2.1 [] (lwr p S SG o h) fun a b hab => ?_
  obtain ⟨l₁, l₂⟩ := hB a b hab
  obtain ⟨p₁, c₁, w₁⟩ := lvpre hP hE₁ l₁
  obtain ⟨p₂, c₂, w₂⟩ := lvpre hP hE₂ l₂
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂⟩
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), l₁.r0, l₂.r0]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), l₁.r1, l₂.r1]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), l₁.r2, l₂.r2]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), l₁.r3, l₂.r3]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [l₁.base.sp, l₂.base.sp, hsp]

end

section
variable {p : Params} {σ₁ σ₂ : State} {S SG : BitVec 32} {KP₁ KP₂ : Nat} {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte}

/-! ## Four leaves in two runs -/

theorem leaf_rel (hv : VSet p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (name : String) {t u j : Nat} (ht : t < p.k)
    (hu : u < 2 ^ (p.a - sh p.a)) (hj : j + 4 ≤ 2 ^ sh p.a) :
    RelCT isa (fun a b => (LR hE₁ t u j a ∧ SkP hE₁ t (u * 2 ^ sh p.a + j) a.mem) ∧
      (LR hE₂ t u j b ∧ SkP hE₂ t (u * 2 ^ sh p.a + j) b.mem))
      (Impl.SlhDsa.Arm.Fors.leafBody ⟨p.n, p.len⟩ p.a name T.code) fun _ _ => True := by
  have hP := FP.of hv
  have hb1 := leaf_bound hP hu hj
  have hb2 := lX_bound hP ht hu hj
  have hka := hP.ka
  have ha := hP.pow_a
  have hX : lX p t u j + 4 < 2 ^ 32 := by omega_using [hb2, hka]
  have hc : u * 2 ^ sh p.a + j + 4 ≤ 2 ^ 14 := by omega_using [hb1, ha]
  unfold Impl.SlhDsa.Arm.Fors.leafBody
  refine relSeq (B₁ := fun w => ∃ w₀, LS hE₁ t u j w₀ 6 (fun _ => sk₁) (u * 2 ^ sh p.a + j) w)
    (B₂ := fun w => ∃ w₀, LS hE₂ t u j w₀ 6 (fun _ => sk₂) (u * 2 ^ sh p.a + j) w)
    (taintF _ (fun a b ⟨ha, hb⟩ => agSub (lr_ag ha.1 hb.1) (by decide)) (ck_leaf1 hv))
    (fun a ha => WP.mono (setupS_ok hP hE₁ ht hX ha.1 ha.2) fun _ h => ⟨a, h⟩)
    (fun b hb => WP.mono (setupS_ok hP hE₂ ht hX hb.1 hb.2) fun _ h => ⟨b, h⟩) ?_
  refine relSeq
    (B₁ := fun w => ∃ w₀, LS hE₁ t u j w₀ 6 (fun k => skv p sk₁ pk₁ a₁ KP₁ (lX p t u j + k)) (u * 2 ^ sh p.a + j) w)
    (B₂ := fun w => ∃ w₀, LS hE₂ t u j w₀ 6 (fun k => skv p sk₂ pk₂ a₂ KP₂ (lX p t u j + k)) (u * 2 ^ sh p.a + j) w)
    (acall_rel hP hE₁ hE₂ hsp T name fun a b ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ => ⟨ha.lr.base, hb.lr.base⟩)
    (fun a ⟨w₀, ha⟩ => WP.mono (lcall_ok hP hE₁ T name ht ha) fun _ h => ⟨w₀, h.congr fun _ _ => prf_out hP hE₁ _⟩)
    (fun b ⟨w₀, hb⟩ => WP.mono (lcall_ok hP hE₂ T name ht hb) fun _ h => ⟨w₀, h.congr fun _ _ => prf_out hP hE₂ _⟩) ?_
  refine relSeq
    (B₁ := fun w => ∃ w₀, LS hE₁ t u j w₀ 3 (fun k => skv p sk₁ pk₁ a₁ KP₁ (lX p t u j + k)) (u * 2 ^ sh p.a + j + 4) w)
    (B₂ := fun w => ∃ w₀, LS hE₂ t u j w₀ 3 (fun k => skv p sk₂ pk₂ a₂ KP₂ (lX p t u j + k)) (u * 2 ^ sh p.a + j + 4) w)
    (taintF _ (fun a b ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ => agSub (lr_ag ha.lr hb.lr) (by decide)) (ck_leaf2 hv))
    (fun a ⟨w₀, ha⟩ => WP.mono (capT_ok hP hE₁ ht hc ha) fun _ h => ⟨w₀, h⟩)
    (fun b ⟨w₀, hb⟩ => WP.mono (capT_ok hP hE₂ ht hc hb) fun _ h => ⟨w₀, h⟩) ?_
  refine relSeq (B₁ := fun w => ∃ w₀ M, LS hE₁ t u j w₀ 3 M (u * 2 ^ sh p.a + j + 4) w)
    (B₂ := fun w => ∃ w₀ M, LS hE₂ t u j w₀ 3 M (u * 2 ^ sh p.a + j + 4) w)
    (acall_rel hP hE₁ hE₂ hsp T name fun a b ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ => ⟨ha.lr.base, hb.lr.base⟩)
    (fun a ⟨w₀, ha⟩ => WP.mono (lcall_ok hP hE₁ T name ht ha) fun _ h => ⟨w₀, _, h⟩)
    (fun b ⟨w₀, hb⟩ => WP.mono (lcall_ok hP hE₂ T name ht hb) fun _ h => ⟨w₀, _, h⟩)
    (taintF _ (fun a b ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ => agSub (lr_ag ha.lr hb.lr) (by decide)) (ck_leaf3 hv))

/-- The loop of the leaves, in one run (`leaves_ok`'s step). -/
theorem leaves_inv (hP : FP p) (hE : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (T : Thash4Impl p.family p.n) (name : String)
    {t u : Nat} (ht : t < p.k) (hu : u < 2 ^ (p.a - sh p.a)) {w₀ : State} (m : Nat) (w : State)
    (hI : ∃ j, j + 4 * m = 2 ^ sh p.a ∧ 0 < m ∧ LI hE t u j w₀ w) :
    WP isa (Impl.SlhDsa.Arm.Fors.leafBody ⟨p.n, p.len⟩ p.a name T.code) w fun w' =>
      isa.eval .ne w' = some (!decide (m = 1)) ∧ ((!decide (m = 1)) = false → LI hE t u (2 ^ sh p.a) w₀ w') ∧
      ((!decide (m = 1)) = true → m - 1 < m ∧ ∃ j, j + 4 * (m - 1) = 2 ^ sh p.a ∧ 0 < m - 1 ∧ LI hE t u j w₀ w') := by
  obtain ⟨j, hjm, hm, hI⟩ := hI
  refine WP.mono (leaf_step hP hE T name ht hu (by omega_using [hjm, hm]) hI) fun w' ⟨hI', hz⟩ => ⟨?_, ?_, ?_⟩
  · rw [eval_ne, hz]
    by_cases e : m = 1
    · rw [decide_eq_true (by omega_using [e, hjm]), decide_eq_true e]
    · rw [decide_eq_false (by omega_using [e, hjm]), decide_eq_false e]
  · intro hc
    have e : m = 1 := by simpa using hc
    rw [show 2 ^ sh p.a = j + 4 by omega_using [e, hjm]]; exact hI'
  · intro hc
    have e : m ≠ 1 := by simpa using hc
    exact ⟨by omega_using [e, hm], j + 4, by omega_using [e, hm, hjm], by omega_using [e, hm], hI'⟩

theorem leaves_rel (hv : VSet p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (name : String) {t u : Nat} (ht : t < p.k)
    (hu : u < 2 ^ (p.a - sh p.a)) {x₁ y₁ : State} :
    RelCT isa (fun a b => LI hE₁ t u 0 x₁ a ∧ LI hE₂ t u 0 y₁ b)
      (.loop (Impl.SlhDsa.Arm.Fors.leafBody ⟨p.n, p.len⟩ p.a name T.code) .ne)
      (fun a b => LI hE₁ t u (2 ^ sh p.a) x₁ a ∧ LI hE₂ t u (2 ^ sh p.a) y₁ b) := by
  have hP := FP.of hv
  have hs4 := hP.pow_s4
  have hs64 := hP.pow_s64
  refine RelCT.mono (relLoop (I₁ := fun m w => ∃ j, j + 4 * m = 2 ^ sh p.a ∧ 0 < m ∧ LI hE₁ t u j x₁ w)
    (I₂ := fun m w => ∃ j, j + 4 * m = 2 ^ sh p.a ∧ 0 < m ∧ LI hE₂ t u j y₁ w)
    (fun m => !decide (m = 1)) (fun m => m - 1) (fun m => relPt fun a b ⟨⟨j, hj, hm, ha⟩, ⟨j', hj', _, hb⟩⟩ => ?_)
    (leaves_inv hP hE₁ T name ht hu) (leaves_inv hP hE₂ T name ht hu) (2 ^ sh p.a / 4))
    (fun a b ⟨ha, hb⟩ => ⟨⟨0, by omega_using [hs4], by omega_using [hs64], ha⟩,
      ⟨0, by omega_using [hs4], by omega_using [hs64], hb⟩⟩) fun _ _ h => h
  rw [show j' = j by omega_using [hj, hj']] at hb
  exact RelCT.mono (leaf_rel hv hE₁ hE₂ hsp T name ht hu (j := j) (by omega_using [hj, hm]))
    (fun x y ⟨ex, ey⟩ => by rw [ex, ey]; exact ⟨⟨ha.lr, ha.skp⟩, ⟨hb.lr, hb.skp⟩⟩) fun _ _ h => h

end

section
variable {p : Params} {σ₁ σ₂ : State} {S SG : BitVec 32} {KP₁ KP₂ : Nat} {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte}

/-! ## The subtrees in two runs -/

/-- The leaf counter cleared, before the leaves of subtree `u`. -/
theorem j0_ok (hE : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) {t u : Nat} {x₀ x : State} (hI : SI hE t u x₀ x) :
    WP isa (.block [.mov .r10 (.imm 0)]) x (fun x₁ => LI hE t u 0 x₁ x₁) := by
  refine wp_mov (eval_imm (by decide)) fun x₁ v₁ => WP.block_nil ?_
  exact ⟨⟨hI.base.upd v₁ (by decide) (by decide), by rw [v₁.other _ (by decide), hI.r6],
    by rw [v₁.other _ (by decide), hI.r7], by rw [v₁.other _ (by decide), hI.r8], by rw [v₁.other _ (by decide), hI.r9],
    by rw [v₁.gpr]; rfl, by rw [v₁.other _ (by decide), hI.r11]⟩, by rw [v₁.mem, Nat.add_zero]; exact hI.skp,
    fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _, rfl, Nat.zero_le _⟩

/-- A subtree's heights, in two runs. -/
theorem subH_rel (hv : VSet p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (t4name ln : String) {t u : Nat} (ht : t < p.k)
    (hu : u < 2 ^ (p.a - sh p.a)) {x₁ y₁ : State} :
    RelCT isa (fun a b => LI hE₁ t u (2 ^ sh p.a) x₁ a ∧ LI hE₂ t u (2 ^ sh p.a) y₁ b)
      (Impl.SlhDsa.Arm.Fors.subtreeHeights ⟨p.n, p.len⟩ p.a t4name ln T.code) fun _ _ => True := by
  have hP := FP.of hv
  unfold Impl.SlhDsa.Arm.Fors.subtreeHeights
  refine relSeq (B₁ := fun y => ∃ x, LI hE₁ t u (2 ^ sh p.a) x₁ x ∧ SA hE₁ t u x y)
    (B₂ := fun y => ∃ x, LI hE₂ t u (2 ^ sh p.a) y₁ x ∧ SA hE₂ t u x y)
    (taintF _ (fun a b ⟨ha, hb⟩ => agSub (lr_ag ha.lr hb.lr) (by decide)) (ck_subA hv))
    (fun a ha => WP.mono (subA_ok hP hE₁ ht ha.lr) fun _ h => ⟨a, ha, h⟩)
    (fun b hb => WP.mono (subA_ok hP hE₂ ht hb.lr) fun _ h => ⟨b, hb, h⟩) ?_
  refine relSeq (B₁ := fun z => ∃ x, LI hE₁ t u (2 ^ sh p.a) x₁ x ∧ SC hE₁ t u x z)
    (B₂ := fun z => ∃ x, LI hE₂ t u (2 ^ sh p.a) y₁ x ∧ SC hE₂ t u x z)
    (lv_rel hP hE₁ hE₂ hsp T t4name ln fun a b ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ =>
      ⟨sa_lva hP hE₁ ht hu ha, sa_lva hP hE₂ ht hu hb⟩)
    (fun a ⟨x, hx, ha⟩ => WP.mono (subC_ok hP hE₁ T t4name ln ht hu hx.nodes ha) fun _ h => ⟨x, hx, h⟩)
    (fun b ⟨x, hx, hb⟩ => WP.mono (subC_ok hP hE₂ T t4name ln ht hu hx.nodes hb) fun _ h => ⟨x, hx, h⟩) ?_
  refine taintF _ (fun a b ⟨⟨x, hx, ha⟩, ⟨y, hy, hb⟩⟩ r hr => ?_) (ck_subR hv)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [ha.base.r4, hb.base.r4]
  · rw [ha.regs _ (by decide), hb.regs _ (by decide), hx.lr.r9, hy.lr.r9]

/-- Subtree `u`, in two runs. -/
theorem sub_rel (hv : VSet p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (t4name ln : String) {t u : Nat} (ht : t < p.k)
    (hu : u < 2 ^ (p.a - sh p.a)) {x₀ y₀ : State} :
    RelCT isa (fun a b => SI hE₁ t u x₀ a ∧ SI hE₂ t u y₀ b)
      (Impl.SlhDsa.Arm.Fors.subtreeBody ⟨p.n, p.len⟩ p.a t4name ln T.code) fun _ _ => True := by
  have hP := FP.of hv
  unfold Impl.SlhDsa.Arm.Fors.subtreeBody
  refine relSeq (B₁ := fun x => LI hE₁ t u 0 x x) (B₂ := fun x => LI hE₂ t u 0 x x)
    (taintF [] (fun _ _ _ _ h => absurd h List.not_mem_nil) ck_j0) (fun _ ha => j0_ok hE₁ ha)
    (fun _ hb => j0_ok hE₂ hb) (relPt fun x₁ y₁ ⟨h₁, h₂⟩ => ?_)
  refine RelCT.seq (RelCT.mono (leaves_rel hv hE₁ hE₂ hsp T t4name ht hu (x₁ := x₁) (y₁ := y₁))
    (fun a b ⟨ea, eb⟩ => by rw [ea, eb]; exact ⟨h₁, h₂⟩) fun _ _ h => h) ?_
  refine relSeq (B₁ := fun z => ∃ x, LI hE₁ t u (2 ^ sh p.a) x₁ x ∧ SH hE₁ t u x z)
    (B₂ := fun z => ∃ x, LI hE₂ t u (2 ^ sh p.a) y₁ x ∧ SH hE₂ t u x z)
    (subH_rel hv hE₁ hE₂ hsp T t4name ln ht hu)
    (fun a ha => WP.mono (subH_ok hP hE₁ T t4name ln ht hu ha.lr ha.nodes) fun _ h => ⟨a, ha, h⟩)
    (fun b hb => WP.mono (subH_ok hP hE₂ T t4name ln ht hu hb.lr hb.nodes) fun _ h => ⟨b, hb, h⟩) ?_
  refine taintF _ (fun a b ⟨⟨x, hx, ha⟩, ⟨y, hy, hb⟩⟩ r hr => ?_) (ck_nextSub hv)
  rw [List.mem_singleton.mp hr, ha.regs _ (by decide), hb.regs _ (by decide), hx.lr.r9, hy.lr.r9]

/-- The loop of the subtrees, in one run (`subs_ok`'s step). -/
theorem subs_inv (hP : FP p) (hE : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (T : Thash4Impl p.family p.n)
    (t4name ln : String) {t : Nat} (ht : t < p.k) {x₀ : State} (m : Nat) (x : State)
    (hI : ∃ u, u + m = 2 ^ (p.a - sh p.a) ∧ 0 < m ∧ SI hE t u x₀ x) :
    WP isa (Impl.SlhDsa.Arm.Fors.subtreeBody ⟨p.n, p.len⟩ p.a t4name ln T.code) x fun x' =>
      isa.eval .ne x' = some (!decide (m = 1)) ∧
      ((!decide (m = 1)) = false → SI hE t (2 ^ (p.a - sh p.a)) x₀ x') ∧
      ((!decide (m = 1)) = true → m - 1 < m ∧ ∃ u, u + (m - 1) = 2 ^ (p.a - sh p.a) ∧ 0 < m - 1 ∧
        SI hE t u x₀ x') := by
  obtain ⟨u, hum, hm, hI⟩ := hI
  refine WP.mono (sub_step hP hE T t4name ln ht (by omega_using [hum, hm]) hI) fun x' ⟨hI', hz⟩ => ⟨?_, ?_, ?_⟩
  · rw [eval_ne, hz]
    by_cases e : m = 1
    · rw [decide_eq_true (by omega_using [e, hum]), decide_eq_true e]
    · rw [decide_eq_false (by omega_using [e, hum]), decide_eq_false e]
  · intro hc
    have e : m = 1 := by simpa using hc
    rw [show 2 ^ (p.a - sh p.a) = u + 1 by omega_using [e, hum]]; exact hI'
  · intro hc
    have e : m ≠ 1 := by simpa using hc
    exact ⟨by omega_using [e, hm], u + 1, by omega_using [e, hm, hum], by omega_using [e, hm], hI'⟩

theorem subs_rel (hv : VSet p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (t4name ln : String) {t : Nat} (ht : t < p.k)
    {x₀ y₀ : State} :
    RelCT isa (fun a b => SI hE₁ t 0 x₀ a ∧ SI hE₂ t 0 y₀ b)
      (.loop (Impl.SlhDsa.Arm.Fors.subtreeBody ⟨p.n, p.len⟩ p.a t4name ln T.code) .ne)
      (fun a b => SI hE₁ t (2 ^ (p.a - sh p.a)) x₀ a ∧ SI hE₂ t (2 ^ (p.a - sh p.a)) y₀ b) := by
  have hP := FP.of hv
  refine RelCT.mono (relLoop (I₁ := fun m x => ∃ u, u + m = 2 ^ (p.a - sh p.a) ∧ 0 < m ∧ SI hE₁ t u x₀ x)
    (I₂ := fun m x => ∃ u, u + m = 2 ^ (p.a - sh p.a) ∧ 0 < m ∧ SI hE₂ t u y₀ x)
    (fun m => !decide (m = 1)) (fun m => m - 1) (fun m => relPt fun a b ⟨⟨u, hu, hm, ha⟩, ⟨u', hu', _, hb⟩⟩ => ?_)
    (subs_inv hP hE₁ T t4name ln ht) (subs_inv hP hE₂ T t4name ln ht) (2 ^ (p.a - sh p.a)))
    (fun a b ⟨ha, hb⟩ => ⟨⟨0, by omega_using [], Nat.two_pow_pos _, ha⟩, ⟨0, by omega_using [], Nat.two_pow_pos _, hb⟩⟩)
    fun _ _ h => h
  rw [show u' = u by omega_using [hu, hu']] at hb
  exact RelCT.mono (sub_rel hv hE₁ hE₂ hsp T t4name ln ht (u := u) (by omega_using [hu, hm]))
    (fun x y ⟨ex, ey⟩ => by rw [ex, ey]; exact ⟨ha, hb⟩) fun _ _ h => h

end

section
variable {p : Params} {σ₁ σ₂ : State} {S SG : BitVec 32} {KP₁ KP₂ : Nat} {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte}

/-! ## The trees in two runs -/

/-- The heights above the subtrees, and the root to lane 0 of `B`, in two runs. -/
theorem topH_rel (hv : VSet p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (t4name ln : String) {t : Nat} (ht : t < p.k)
    {x₀ y₀ : State} :
    RelCT isa (fun a b => SI hE₁ t (2 ^ (p.a - sh p.a)) x₀ a ∧ SI hE₂ t (2 ^ (p.a - sh p.a)) y₀ b)
      (Impl.SlhDsa.Arm.Fors.topHeights ⟨p.n, p.len⟩ p.a t4name ln T.code) fun _ _ => True := by
  have hP := FP.of hv
  unfold Impl.SlhDsa.Arm.Fors.topHeights
  by_cases hsa : sh p.a < p.a
  · rw [ite_eq_left hsa]
    refine relSeq (B₁ := TR hE₁ t) (B₂ := TR hE₂ t) ?_
      (fun a ha => WP.seq (WP.mono (topA_ok hP hE₁ ht ⟨ha.base, ha.r6, ha.r7, ha.r8, ha.r11⟩) fun y hy =>
        WP.mono (topC_ok hP hE₁ T t4name ln ht hsa hy ha.roots) fun _ hc => hc.tr))
      (fun b hb => WP.seq (WP.mono (topA_ok hP hE₂ ht ⟨hb.base, hb.r6, hb.r7, hb.r8, hb.r11⟩) fun y hy =>
        WP.mono (topC_ok hP hE₂ T t4name ln ht hsa hy hb.roots) fun _ hc => hc.tr))
      (taintF _ (fun a b ⟨ha, hb⟩ => agSub (tr_ag ha hb) (by decide)) (ck_topR hv))
    refine relSeq (B₁ := fun y => ∃ x, SI hE₁ t (2 ^ (p.a - sh p.a)) x₀ x ∧ TA hE₁ t x y)
      (B₂ := fun y => ∃ x, SI hE₂ t (2 ^ (p.a - sh p.a)) y₀ x ∧ TA hE₂ t x y)
      (taintF _ (fun a b ⟨ha, hb⟩ => agSub (si_ag ha hb) (by decide)) (ck_topA hv))
      (fun a ha => WP.mono (topA_ok hP hE₁ ht ⟨ha.base, ha.r6, ha.r7, ha.r8, ha.r11⟩) fun _ h => ⟨a, ha, h⟩)
      (fun b hb => WP.mono (topA_ok hP hE₂ ht ⟨hb.base, hb.r6, hb.r7, hb.r8, hb.r11⟩) fun _ h => ⟨b, hb, h⟩)
      (lv_rel hP hE₁ hE₂ hsp T t4name ln fun a b ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ =>
        ⟨ta_lva hP hE₁ ht hsa ha, ta_lva hP hE₂ ht hsa hb⟩)
  · rw [ite_eq_right hsa]
    exact relSeq (B₁ := SI hE₁ t (2 ^ (p.a - sh p.a)) x₀) (B₂ := SI hE₂ t (2 ^ (p.a - sh p.a)) y₀)
      (relNoMem fun _ h => absurd h List.not_mem_nil) (fun _ ha => WP.block_nil ha) (fun _ hb => WP.block_nil hb)
      (taintF _ (fun a b ⟨ha, hb⟩ => agSub (si_ag ha hb) (by decide)) (ck_topR hv))

/-- Tree `t`, in two runs. -/
theorem tree_rel (hv : VSet p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (t4name ln : String) {t : Nat} (ht : t < p.k) :
    RelCT isa (fun a b => TL hE₁ t a ∧ TL hE₂ t b)
      (Impl.SlhDsa.Arm.Fors.treeBody ⟨p.n, p.len⟩ p.a p.k t4name ln T.code) fun _ _ => True := by
  have hP := FP.of hv
  unfold Impl.SlhDsa.Arm.Fors.treeBody
  refine relSeq (B₁ := fun x => SI hE₁ t 0 x x) (B₂ := fun x => SI hE₂ t 0 x x)
    (taintF _ (fun a b ⟨ha, hb⟩ => agSub (tl_ag ha hb) (by decide)) (ck_tree0 hv))
    (fun _ ha => WP.mono (tree0_ok hP hE₁ ht ha) fun _ h => h.1)
    (fun _ hb => WP.mono (tree0_ok hP hE₂ ht hb) fun _ h => h.1) (relPt fun x₀ y₀ ⟨h₁, h₂⟩ => ?_)
  refine RelCT.seq (RelCT.mono (subs_rel hv hE₁ hE₂ hsp T t4name ln ht (x₀ := x₀) (y₀ := y₀))
    (fun a b ⟨ea, eb⟩ => by rw [ea, eb]; exact ⟨h₁, h₂⟩) fun _ _ h => h) ?_
  exact relSeq (B₁ := TR hE₁ t) (B₂ := TR hE₂ t) (topH_rel hv hE₁ hE₂ hsp T t4name ln ht)
    (fun _ ha => WP.mono (topH_ok hP hE₁ T t4name ln ht ha) fun _ h => h.tr)
    (fun _ hb => WP.mono (topH_ok hP hE₂ T t4name ln ht hb) fun _ h => h.tr)
    (taintF _ (fun a b ⟨ha, hb⟩ => agSub (tr_ag ha hb) (by decide)) (ck_treeEnd hv))

/-- The loop of the trees, in one run (`trees_ok`'s step). -/
theorem trees_inv (hP : FP p) (hE : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (T : Thash4Impl p.family p.n)
    (t4name ln : String) (m : Nat) (u : State) (hI : ∃ t, t + m = p.k ∧ 0 < m ∧ TL hE t u) :
    WP isa (Impl.SlhDsa.Arm.Fors.treeBody ⟨p.n, p.len⟩ p.a p.k t4name ln T.code) u fun u' =>
      isa.eval .ne u' = some (!decide (m = 1)) ∧ ((!decide (m = 1)) = false → TL hE p.k u') ∧
      ((!decide (m = 1)) = true → m - 1 < m ∧ ∃ t, t + (m - 1) = p.k ∧ 0 < m - 1 ∧ TL hE t u') := by
  obtain ⟨t, htm, hm, hl⟩ := hI
  refine WP.mono (tree_step hP hE T t4name ln (by omega_using [htm, hm]) hl) fun u' ⟨hl', hz⟩ => ⟨?_, ?_, ?_⟩
  · rw [eval_ne, hz]
    by_cases e : m = 1
    · rw [decide_eq_true (by omega_using [e, htm]), decide_eq_true e]
    · rw [decide_eq_false (by omega_using [e, htm]), decide_eq_false e]
  · intro hc
    have e : m = 1 := by simpa using hc
    rw [show p.k = t + 1 by omega_using [e, htm]]; exact hl'
  · intro hc
    have e : m ≠ 1 := by simpa using hc
    exact ⟨by omega_using [e, hm], t + 1, by omega_using [e, hm, htm], by omega_using [e, hm], hl'⟩

theorem trees_rel (hv : VSet p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (t4name ln : String) :
    RelCT isa (fun a b => TL hE₁ 0 a ∧ TL hE₂ 0 b)
      (.loop (Impl.SlhDsa.Arm.Fors.treeBody ⟨p.n, p.len⟩ p.a p.k t4name ln T.code) .ne)
      (fun a b => TL hE₁ p.k a ∧ TL hE₂ p.k b) := by
  have hP := FP.of hv
  have hk1 := hP.vp.k1
  refine RelCT.mono (relLoop (I₁ := fun m u => ∃ t, t + m = p.k ∧ 0 < m ∧ TL hE₁ t u)
    (I₂ := fun m u => ∃ t, t + m = p.k ∧ 0 < m ∧ TL hE₂ t u)
    (fun m => !decide (m = 1)) (fun m => m - 1) (fun m => relPt fun a b ⟨⟨t, htm, hm, ha⟩, ⟨t', htm', _, hb⟩⟩ => ?_)
    (trees_inv hP hE₁ T t4name ln) (trees_inv hP hE₂ T t4name ln) p.k)
    (fun a b ⟨ha, hb⟩ => ⟨⟨0, by omega_using [], by omega_using [hk1], ha⟩, ⟨0, by omega_using [], by omega_using [hk1], hb⟩⟩)
    fun _ _ h => h
  rw [show t' = t by omega_using [htm, htm']] at hb
  exact RelCT.mono (tree_rel hv hE₁ hE₂ hsp T t4name ln (t := t) (by omega_using [htm, hm]))
    (fun x y ⟨ex, ey⟩ => by rw [ex, ey]; exact ⟨ha, hb⟩) fun _ _ h => h

/-! ## `T_k` of the roots, and the whole function, in two runs -/

theorem pk_rel (hv : VSet p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (name : String) :
    RelCT isa (fun a b => Base hE₁ a ∧ Base hE₂ b)
      (Impl.SlhDsa.Arm.Fors.pkFors ⟨p.n, p.len⟩ p.k name T.code) fun _ _ => True := by
  have hP := FP.of hv
  have hn := hP.n32
  have hkb := hP.kb
  have hf := hE₁.scr_fit
  have h8 : (p.n + 32 + p.k * p.n) % 8 = 0 := by
    have h1 := hP.sz.n8
    have h2 : p.k * p.n % 8 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_mul_left _ _))
    omega_using [h1, h2]
  unfold Impl.SlhDsa.Arm.Fors.pkFors
  refine relSeq (B₁ := Base hE₁) (B₂ := Base hE₂)
    (taintF _ (fun a b ⟨ha, hb⟩ => base_ag ha hb) (ck_pkFields hv))
    (fun _ ha => WP.mono (pkFields_ok hP hE₁ ha) fun _ h => h.1)
    (fun _ hb => WP.mono (pkFields_ok hP hE₂ hb) fun _ h => h.1) ?_
  refine relSeq (B₁ := fun u => ∃ x, Base hE₁ x ∧ TKeep x u) (B₂ := fun u => ∃ x, Base hE₂ x ∧ TKeep x u)
    (tcall_ct (o := Layout.oB) (st := Layout.strideB) (len := p.n + 32 + p.k * p.n) (by flay) (by flay)
      (by omega_using []) h8 (by simp only [Layout.strideB]; omega_using [hkb])
      (by simp only [Layout.strideB]; omega_using [hn]) hP.vp.fam.lenK hf T name
      (fun a ha => ⟨ha.r4, hE₁.scr_mem ha.wr⟩) (fun b hb => ⟨hb.r4, hE₂.scr_mem hb.wr⟩)
      fun a b ha hb => by rw [ha.sp, hb.sp, hsp])
    (fun a ha => WP.mono (tcall_keep (o := Layout.oB) (st := Layout.strideB) (len := p.n + 32 + p.k * p.n)
      (by flay) (by flay) (by omega_using []) h8 (by simp only [Layout.strideB]; omega_using [hkb])
      (by simp only [Layout.strideB]; omega_using [hn]) hP.vp.fam.lenK hf T name ha.r4 (hE₁.scr_mem ha.wr))
      fun _ h => ⟨a, ha, h⟩)
    (fun b hb => WP.mono (tcall_keep (o := Layout.oB) (st := Layout.strideB) (len := p.n + 32 + p.k * p.n)
      (by flay) (by flay) (by omega_using []) h8 (by simp only [Layout.strideB]; omega_using [hkb])
      (by simp only [Layout.strideB]; omega_using [hn]) hP.vp.fam.lenK hf T name hb.r4 (hE₂.scr_mem hb.wr))
      fun _ h => ⟨b, hb, h⟩) ?_
  refine taintF _ (fun a b ⟨⟨x, hx, kx⟩, ⟨y, hy, ky⟩⟩ r hr => ?_) (ck_pkCopy hv)
  rw [List.mem_singleton.mp hr, kx.2.2.2 _ (by decide) (by decide), ky.2.2.2 _ (by decide) (by decide), hx.r4, hy.r4]

/-- The prologue, to the trees' invariant at the first tree. -/
theorem tl0_ok (hP : FP p) (hE : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) :
    WP isa (.seq (.block Impl.SlhDsa.Arm.Fors.pro) (.seq (Impl.SlhDsa.Arm.Fors.indices p.a p.k)
      (.block ([.mov .r7 (.imm 0), .mov .r11 (.imm 0)] : List Instr)))) σ₁ (TL hE 0) :=
  WP.mono (front_ok hP hE) fun u ⟨hb, r8, r7, r11⟩ => ⟨hb, by rw [r7]; rfl,
    by rw [r8, Nat.zero_mul]; exact (BitVec.add_zero SG).symm, by rw [r11, Nat.zero_mul]; rfl,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem fors_rel (hv : VSet p) (hE₁ : Entry p σ₁ S SG KP₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S SG KP₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (T : Thash4Impl p.family p.n) (t4name ln : String) :
    RelCT isa (fun a b => a = σ₁ ∧ b = σ₂)
      (Impl.SlhDsa.Arm.Fors.forsSign ⟨p.n, p.len⟩ p.a p.k t4name ln T.code) fun _ _ => True := by
  have hP := FP.of hv
  unfold Impl.SlhDsa.Arm.Fors.forsSign
  refine relSeq (B₁ := TL hE₁ 0) (B₂ := TL hE₂ 0) (taintF _ (fun a b ⟨ea, eb⟩ r hr => ?_) (ck_front hv))
    (fun _ ea => by rw [ea]; exact tl0_ok hP hE₁) (fun _ eb => by rw [eb]; exact tl0_ok hP hE₂) ?_
  · rw [ea, eb]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hE₁.r0, hE₂.r0]
    · rw [hE₁.r1, hE₂.r1]
  refine RelCT.seq (trees_rel hv hE₁ hE₂ hsp T t4name ln) ?_
  exact relSeq (B₁ := Base hE₁) (B₂ := Base hE₂)
    (RelCT.mono (pk_rel hv hE₁ hE₂ hsp T t4name) (fun a b ⟨ha, hb⟩ => ⟨ha.base, hb.base⟩) fun _ _ h => h)
    (fun _ ha => WP.mono (pk_ok hP hE₁ T t4name ha.base ha.roots) fun _ h => h.1)
    (fun _ hb => WP.mono (pk_ok hP hE₂ T t4name hb.base hb.roots) fun _ h => h.1)
    (taintF _ (fun a b ⟨ha, hb⟩ => base_ag ha hb) ck_restore)

end

/-- `forsSign` is constant time. -/
theorem fors_ct {p : Params} (hv : VSet p) (T : Thash4Impl p.family p.n) (t4name ln : String) :
    ConstantTime isa (forsContract p).pre (forsContract p).pub
      (Impl.SlhDsa.Arm.Fors.forsSign ⟨p.n, p.len⟩ p.a p.k t4name ln T.code) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  obtain ⟨_, _, hE₁⟩ := entry_of h₁
  obtain ⟨_, _, hE₂⟩ := entry_of h₂
  obtain ⟨p0, p1, psp⟩ := hp
  rw [← p0, ← p1] at hE₂
  exact (fors_rel hv hE₁ hE₂ psp T t4name ln _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## A state satisfying the precondition -/

/-- The witness: zeros everywhere, `scratch` at `0x100000`, the signature at `0x10000`. -/
def fsat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x100000 | .r1 => 0x10000 | _ => 0
  sp := 0x200000
  n := false
  z := false
  c := false
  v := false
  mem := satMem 0x100000 p.n
  rd := []
  wr := [⟨State.addr 0x100000, scratchLen⟩, ⟨State.addr 0x10000, p.forsSigLen⟩]

theorem fsat_pre {p : Params} (hv : VSet p) : (forsContract p).pre (fsat p) := by
  have hl := (FP.of hv).sigLen
  have hS : (State.addr (0x100000 : BitVec 32)).toNat = 0x100000 := rfl
  have hG : (State.addr (0x10000 : BitVec 32)).toNat = 0x10000 := rfl
  refine ⟨⟨rfl, rfl, by show (0x100000 : BitVec 32).toNat + scratchLen ≤ _; decide,
    by show (State.addr (0x10000 : BitVec 32)).toNat + p.forsSigLen ≤ _; rw [hG]; omega_using [hl],
    Offset.disjoint_of_le (by show (State.addr (0x10000 : BitVec 32)).toNat + p.forsSigLen ≤
        (State.addr (0x100000 : BitVec 32)).toNat; rw [hG, hS]; omega_using [hl])
      (by show (State.addr (0x100000 : BitVec 32)).toNat + Layout.oSigTmp ≤ _; rw [hS]; decide),
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
    ⟨List.replicate p.n 0, List.replicate 16 0, satEnv p (FP.of hv).n32 0x100000⟩⟩

/-! ## `Verified` -/

/-- `forsSign`'s correctness, for the code of `Shake.forsCode` with `thash4` `T`. -/
theorem fors_correctF {p : Params} (hv : VSet p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) :
    ∀ s, (forsContract p).pre s → ∃ t s', Exec isa (Impl.SlhDsa.Arm.Shake.forsCode p f) s t s' ∧
      abiPreserved s s' ∧ (forsContract p).post s s' := by
  unfold Impl.SlhDsa.Arm.Shake.forsCode Impl.SlhDsa.Arm.Shake.layout
  rw [ht4]
  exact fors_correct (FP.of hv) T _ _

/-- `forsSign` meets `forsContract`, for each of the four parameter sets
(`VSet`) and every implementation `T` of `thash4` (`f.t4 = T.code`: `rfl`
for `Shake.Fns.ofSet p set` with `T := shakeImpl p.n hn` and for
`Shake.Fns.ofSha2 p T.code "128s"`). -/
theorem fors_verified {p : Params} (hv : VSet p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) :
    Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode p f) (forsContract p) := by
  refine ⟨fors_correctF hv T ht4, ?_, ⟨fsat p, fsat_pre hv⟩⟩
  unfold Impl.SlhDsa.Arm.Shake.forsCode Impl.SlhDsa.Arm.Shake.layout
  rw [ht4]
  exact fors_ct hv T _ _

/-! ## Frames, indirect calls, and calls of `forsSign` -/

/-- `forsSign` has no frames, as `thash4`. -/
theorem fors_noFrames (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : f.t4.noFrames = true) :
    (Impl.SlhDsa.Arm.Shake.forsCode p f).noFrames = true := by
  have hl := Levels.levels_noFrames (Impl.SlhDsa.Arm.Shake.layout p) f.t4name h
  have ht : (Impl.SlhDsa.Arm.Fors.topHeights (Impl.SlhDsa.Arm.Shake.layout p) p.a f.t4name f.levelsName
      f.t4).noFrames = true := by
    unfold Impl.SlhDsa.Arm.Fors.topHeights
    split <;> simp [Impl.SlhDsa.Arm.Fors.topA, Impl.SlhDsa.Arm.Fors.copyLoop, Code.noFrames, hl]
  simp [Impl.SlhDsa.Arm.Shake.forsCode, Impl.SlhDsa.Arm.Fors.forsSign, Impl.SlhDsa.Arm.Fors.treeBody,
    Impl.SlhDsa.Arm.Fors.subtreeBody, Impl.SlhDsa.Arm.Fors.leafBody, Impl.SlhDsa.Arm.Fors.subtreeHeights,
    Impl.SlhDsa.Arm.Fors.pkFors, Impl.SlhDsa.Arm.Fors.indices, Impl.Words.Arm.zeroLoop, thashCall, Code.noFrames, h,
    hl, ht]

/-- What the cleanup of its callers needs of `forsSign`: no frame and no
indirect call, given the same of `thash4`. -/
theorem fors_codeOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : CodeOk f.t4 0) :
    CodeOk (Impl.SlhDsa.Arm.Shake.forsCode p f) 0 := by
  have tc : ∀ o st len c, CodeOk (thashCall f.t4name f.t4 o st len c) 0 := fun _ _ _ _ =>
    CodeOk.seq (CodeOk.block _) (CodeOk.call h)
  have lv : CodeOk (.call f.levelsName (Impl.SlhDsa.Arm.Tree.levels (Impl.SlhDsa.Arm.Shake.layout p) f.t4name f.t4))
      0 := CodeOk.call (Levels.levels_codeOk _ _ h)
  have leaf : CodeOk (Impl.SlhDsa.Arm.Fors.leafBody (Impl.SlhDsa.Arm.Shake.layout p) p.a f.t4name f.t4) 0 :=
    CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.seq (tc _ _ _ _)
      (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.seq (tc _ _ _ _)
        (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop (CodeOk.block _)) (CodeOk.block _))))))
  have subH : CodeOk (Impl.SlhDsa.Arm.Fors.subtreeHeights (Impl.SlhDsa.Arm.Shake.layout p) p.a f.t4name
      f.levelsName f.t4) 0 := CodeOk.seq (CodeOk.block _) (CodeOk.seq lv (CodeOk.block _))
  have sub : CodeOk (Impl.SlhDsa.Arm.Fors.subtreeBody (Impl.SlhDsa.Arm.Shake.layout p) p.a f.t4name
      f.levelsName f.t4) 0 :=
    CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop leaf) (CodeOk.seq subH (CodeOk.block _)))
  have top : CodeOk (Impl.SlhDsa.Arm.Fors.topHeights (Impl.SlhDsa.Arm.Shake.layout p) p.a f.t4name
      f.levelsName f.t4) 0 := by
    unfold Impl.SlhDsa.Arm.Fors.topHeights
    split
    · exact CodeOk.seq (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.seq (CodeOk.block _)
        (CodeOk.loop (CodeOk.block _))) (CodeOk.block _))) lv) (CodeOk.block _)
    · exact CodeOk.seq (CodeOk.block _) (CodeOk.block _)
  have tree : CodeOk (Impl.SlhDsa.Arm.Fors.treeBody (Impl.SlhDsa.Arm.Shake.layout p) p.a p.k f.t4name
      f.levelsName f.t4) 0 :=
    CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.block _)))
      (CodeOk.seq (CodeOk.loop sub) (CodeOk.seq top (CodeOk.block _)))
  have pk : CodeOk (Impl.SlhDsa.Arm.Fors.pkFors (Impl.SlhDsa.Arm.Shake.layout p) p.k f.t4name f.t4) 0 :=
    CodeOk.seq (CodeOk.block _) (CodeOk.seq (tc _ _ _ _) (CodeOk.block _))
  exact CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.block _)))
    (CodeOk.seq (CodeOk.loop tree) (CodeOk.seq pk (CodeOk.block _)))

/-- A call of `forsSign`, given its precondition at the call's entry
(narrowed to the regions `rd` and `wr`): it calls `thash4` and `levels`, and
has no frames (`WP.callCalls`). -/
theorem forscall_ok {p : Params} (hv : VSet p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) (fn : String) {s : State} {rd wr : List Region}
    (hpre : (forsContract p).pre (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame wr s.mem s'.mem →
      (∀ r ∈ preserved, r ≠ .lr → s'.gpr r = s.gpr r) →
      (forsContract p).post (s.callEntry.withRegions rd wr) (s'.withRegions rd wr) → Q s') :
    WP isa (.call fn (Impl.SlhDsa.Arm.Shake.forsCode p f)) s Q :=
  WP.callCalls (fors_correctF hv T ht4) hpre hc hw (fun s' h₁ h₂ h₃ h₄ h₅ _ h₇ => hQ s' h₁ h₂ h₃ h₄ h₅ h₇)
    (fors_noFrames p f (by rw [ht4]; exact T.noFrames))

end VG.Proof.SlhDsa.Arm.Fors
