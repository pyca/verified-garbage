module

public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Verify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Verify
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Base
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Hash
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Compute
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Call3
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp3
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MatrixMask
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlDsa.Verify.Final
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Hash
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Compute
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
meta import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
meta import VerifiedGarbage.Proof.MlDsa.Verify.Final

/-!
# ML-DSA verification on AArch64: the comparison of `c̃′` with `c̃`

`cmpAnd a b n` ORs the XORs of the `n` bytes at `a` and `b` into `x10`, then
ANDs `(x10 - 1) >> 63`, 1 exactly when they are equal, into `x24`
(`cmpAnd_ok`), without a branch on the bytes: its addresses and branches
depend only on the pointers (`cmp_taint`, in `Final.lean`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlKem.AArch64 (Keep Only wp_ldrb wp_eor wp_orr wp_addImm wp_subImm wp_lsr wp_movz wp_nil count_loop
  ptr_add ptr_zero)
open VG.Proof.MlKem.AArch64.Decaps (xor_zero_iff bytesAt_succ')
open VG.Spec.Sha3 (bytesAt)

theorem shr_val (x : BitVec 64) (h : x.toNat < 256) : (x - 1) >>> 63 = if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · subst hx; decide
  · rw [ite_eq_right hx]
    have h1 : 1 ≤ x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hx
      · exact h0
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (by
      show (1 : BitVec 64).toNat ≤ x.toNat; exact h1)]
    show (x.toNat - 1) >>> 63 = 0
    rw [Nat.shiftRight_eq_div_pow]
    omega_using [h]

/-- After `k` of the `n` bytes at `A` and `B`. -/
structure CI (A B : Addr) (n : Nat) (s : State) (k : Nat) (u : State) : Prop where
  keep : Keep [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11] s u
  mem : u.mem = s.mem
  x0 : u.gpr .x0 = A + BitVec.ofNat 64 k
  x1 : u.gpr .x1 = B + BitVec.ofNat 64 k
  x2 : (u.gpr .x2).toNat = n - k
  x10 : (u.gpr .x10).toNat < 256
  eq : u.gpr .x10 = 0 ↔ bytesAt s.mem A k = bytesAt s.mem B k

theorem cstep {A B : Addr} {n : Nat} {s : State} (hn : n < 2 ^ 32)
    (ha : InRegions (s.rd ++ s.wr) A n) (hb : InRegions (s.rd ++ s.wr) B n) {k : Nat} (hk : k < n)
    {u : State} (h : CI A B n s k u) :
    WP isa (.block cmpBody) u fun u' => CI A B n s (k + 1) u' ∧ ((u'.gpr .x2).toNat ≠ 0 ↔ k + 1 ≠ n) := by
  have in₁ : InRegions (u.rd ++ u.wr) (A + BitVec.ofNat 64 k) 1 := by
    rw [h.keep.rd, h.keep.wr]; exact inRegions_sub ha (by omega_using [hk]) (by omega_using [hn])
  have in₂ : InRegions (u.rd ++ u.wr) (B + BitVec.ofNat 64 k) 1 := by
    rw [h.keep.rd, h.keep.wr]; exact inRegions_sub hb (by omega_using [hk]) (by omega_using [hn])
  refine wp_ldrb (a := A + BitVec.ofNat 64 k) (by decide) (by rw [h.x0, ptr_zero]) in₁ fun u₁ g₁ v₁ => ?_
  refine wp_ldrb (a := B + BitVec.ofNat 64 k) (by decide) (by rw [g₁.get .x1, h.x1, ptr_zero])
    (by rw [g₁.rd, g₁.wr]; exact in₂) fun u₂ g₂ v₂ => ?_
  refine wp_eor fun u₃ g₃ v₃ => wp_orr fun u₄ g₄ v₄ => wp_addImm (by decide) fun u₅ g₅ v₅ =>
    wp_addImm (by decide) fun u₆ g₆ v₆ => wp_subImm (by decide) fun u₇ g₇ v₇ => wp_nil ?_
  have o₇ : Only [.x0, .x1, .x2, .x9, .x10, .x11] u u₇ :=
    ((((((g₁.trans g₂).trans g₃).trans g₄).trans g₅).trans g₆).trans g₇).mono
  have m₁ : u₁.mem = s.mem := by rw [g₁.mem, h.mem]
  have x9 : u₃.gpr .x9 = (s.mem (A + BitVec.ofNat 64 k)).setWidth 64 ^^^
      (s.mem (B + BitVec.ofNat 64 k)).setWidth 64 := by
    rw [v₃, g₂.get .x9, v₁, v₂, m₁, h.mem]
  have x10 : u₇.gpr .x10 = u.gpr .x10 ||| u₃.gpr .x9 := by
    rw [g₇.get .x10, g₆.get .x10, g₅.get .x10, v₄, g₃.get .x10, g₂.get .x10, g₁.get .x10]
  have x2 : u₇.gpr .x2 = u.gpr .x2 - BitVec.ofNat 64 1 := by
    rw [v₇, g₆.get .x2, g₅.get .x2, g₄.get .x2, g₃.get .x2, g₂.get .x2, g₁.get .x2]
  have hx2 : (u₇.gpr .x2).toNat = n - (k + 1) := by
    rw [x2, BitVec.toNat_sub_of_le (show (BitVec.ofNat 64 1).toNat ≤ (u.gpr .x2).toNat by
      rw [h.x2, BitVec.toNat_ofNat]; omega_using [hk]), h.x2, BitVec.toNat_ofNat]
    omega_using []
  refine ⟨⟨h.keep.trans o₇.keep |>.mono, by rw [o₇.mem, h.mem], ?_, ?_, hx2, ?_, ?_⟩, by rw [hx2]; omega_using [hk]⟩
  · rw [g₇.get .x0, g₆.get .x0, v₅, g₄.get .x0, g₃.get .x0, g₂.get .x0, g₁.get .x0, h.x0, ptr_add]
  · rw [g₇.get .x1, v₆, g₅.get .x1, g₄.get .x1, g₃.get .x1, g₂.get .x1, g₁.get .x1, h.x1, ptr_add]
  · rw [x10, BitVec.toNat_or, x9, BitVec.toNat_xor, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have a := (s.mem (A + BitVec.ofNat 64 k)).isLt
    have b := (s.mem (B + BitVec.ofNat 64 k)).isLt
    have c := h.x10
    exact Nat.or_lt_two_pow (n := 8) c (Nat.xor_lt_two_pow (by omega_using []) (by omega_using []))
  · have e1 : u.gpr .x10 ||| u₃.gpr .x9 = 0 ↔ u.gpr .x10 = 0 ∧ u₃.gpr .x9 = 0 := BitVec.or_eq_zero_iff
    rw [x10, e1, h.eq, x9, xor_zero_iff, bytesAt_succ', bytesAt_succ']
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]
    · intro e
      obtain ⟨h1, h2⟩ := List.append_inj e (by rw [Proof.MlKem.bytesAt_length, Proof.MlKem.bytesAt_length])
      exact ⟨h1, List.head_eq_of_cons_eq h2⟩

theorem cmpAnd_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {a b : Ptr} {n : Nat}
    (hn : 0 < n) (hn' : n < 65536) (ha : inB (rbs ++ wbs) a n = true) (hb : inB (rbs ++ wbs) b n = true) :
    WP isa (cmpAnd a b n) s fun s' => PPostB S s s' [] ∧
      s'.gpr .x24 = ((s.gpr .x24).setWidth 32 &&&
        (if bytesAt s.mem (pa s a) n = bytesAt s.mem (pa s b) n then (1 : BitVec 64) else 0).setWidth 32).setWidth 64 := by
  have hA := L.inR ha
  have hB := L.inR hb
  have hok : ∀ x ∈ [(Reg.x0, Arg.ptr a), (.x1, .ptr b), (.x2, .imm n)], x.2.Ok ∧ x.1 ∈ argRegs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    exacts [⟨ptr_ok (L.ptrBs ha), .inl rfl⟩, ⟨ptr_ok (L.ptrBs hb), .inr (.inl rfl)⟩, ⟨trivial, .inr (.inr (.inl rfl))⟩]
  unfold cmpAnd
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (glue_ok hok (by simp only [List.map_cons, List.map_nil]; decide) s) fun s₁ h₁ => wp_movz fun s₂ h₂ e₂ => wp_nil ?_
  have a0 := Args.r0 h₁; have a1 := Args.r1 h₁; have a2 := Args.r2 h₁
  have k₂ : Keep [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11] s s₂ :=
    (h₁.2.trans h₂.keep).mono (by decide)
  have c₀ : CI (pa s a) (pa s b) n s 0 s₂ :=
    ⟨k₂, by rw [h₂.mem, h₁.1.2], by rw [h₂.get .x0, a0, ptr_zero]; rfl, by rw [h₂.get .x1, a1, ptr_zero]; rfl,
      by rw [h₂.get .x2, a2]; simp only [Arg.val, BitVec.toNat_ofNat]; omega_using [hn'], by rw [e₂]; decide,
      by rw [e₂]; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
  refine WP.seq (WP.mono (count_loop (cr := .x2) hn (CI (pa s a) (pa s b) n s)
    (fun k hk u h => cstep (by omega_using [hn']) hA hB hk h) c₀) fun s₃ h₃ => ?_)
  refine wp_subImm (by decide) fun s₄ h₄ e₄ => wp_lsr (by decide) fun s₅ h₅ e₅ =>
    wp_and32 fun s₆ h₆ e₆ => wp_nil ?_
  have o₆ : Only [.x10, .x24] s₃ s₆ := ((h₄.trans h₅).trans h₆).mono
  have k₆ : Keep [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x24] s s₆ :=
    (h₃.keep.trans o₆.keep).mono (by decide)
  refine ⟨postB_of_keep k₆ (by decide) (by rw [o₆.mem, h₃.mem]; exact Frame.refl _ _), ?_⟩
  have x24 : s₅.gpr .x24 = s.gpr .x24 := by
    rw [h₅.get .x24 (by decide), h₄.get .x24 (by decide), h₃.keep.gpr .x24 (by decide)]
  have x10 : s₅.gpr .x10 = (s₃.gpr .x10 - 1) >>> 63 := by rw [e₅, e₄]; rfl
  rw [e₆, x24, x10, shr_val _ h₃.x10]
  have he := h₃.eq
  by_cases e : bytesAt s.mem (pa s a) n = bytesAt s.mem (pa s b) n
  · rw [ite_eq_left (he.mpr e), ite_eq_left e]
  · rw [ite_eq_right (fun h => e (he.mp h)), ite_eq_right e]

end VG.Proof.MlDsa.AArch64.Verify

end

/-! Three-way matrix expansion during verification: preserve decoded hints and z, and mask failed batches without a branch. -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params Bounds rejNTTPoly minBounds)
open VG.Proof.MlDsa (Reduced polyAt coeffAt poly4 seed4)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.KeyGen (masked_one masked_zero)

/-- `VA`, and `ρ` in the three seed slots. -/
structure VRs (p : Params) (σ : State) (e : Nat) (s : State) : Prop where
  va : VA p σ e s
  pre : ∀ k < 3,bytesAt s.mem (pa s (sc (oSA4+34*k))) 32 = (vPk p σ).take 32

structure VS (p : Params) (σ : State) (e j : Nat) (s : State) : Prop where
  vr : VRs p σ e s
  done : ∀ k < j,bytesAt s.mem (pa s (sc (oSA4+34*k))) 34 = seedOf p σ (e+k)

theorem VS.va {p : Params} {σ : State} {e j : Nat} {s : State} (h : VS p σ e j s) : VA p σ e s := h.vr.va

theorem VRs.keep {p : Params} (hF : VFacts p) {S : Nat} {σ : State} (hp : vPre p S σ) {e : Nat} {s t : State}
    (h : VRs p σ e s) {ws : List (Ptr × Nat)} (hP : PPostB S s t ws) (ha : VA p σ e t ∨ VAChk p e ws)
    (hc : ∀ k < 3,keepB (vR p) (vW p) ws (sc (oSA4+34*k)) 32 = true)
    (h24 : t.gpr .x24 = s.gpr .x24) : VRs p σ e t :=
  ⟨ha.elim id fun c => h.va.keep hF hp hP c h24,fun k hk => by
    rw [(h.va.vz.vc.lay hF hp).keepBytes hP (hc k hk)]; exact h.pre k hk⟩

/-- `ρ` in the seed slots below `j`. -/
structure VRho (p : Params) (σ : State) (j : Nat) (s : State) : Prop where
  va : VA p σ 0 s
  done : ∀ k < j,bytesAt s.mem (pa s (sc (oSA4+34*k))) 32 = (vPk p σ).take 32

theorem vrho_ok {p : Params} (hF : VFacts p) {S : Nat} {σ : State} (hp : vPre p S σ) {j : Nat} (hj : j < 3)
    {s : State} (h : VRho p σ j s) : WP isa (.block (copySeed j)) s (VRho p σ (j+1)) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := scr_eq p
  have L := h.va.vz.vc.lay hF hp
  refine WP.mono (copySeed_generic L (by vlayd) (by vlayd) (by vlayd)) fun t ⟨hP,hk1,hb⟩ => ?_
  refine ⟨h.va.keep hF hp hP (by vachk hF) (hk1.get .x24),fun k hk => ?_⟩
  by_cases heq : k = j
  · subst k
    rw [sc_pa hP,hb,h.va.rho]
  · rw [L.keepBytes hP (by vlayd)]
    exact h.done k (by omega_using [hk, heq])

theorem vrhos_piece {p : Params} (hF : VFacts p) {S : Nat} :
    VPiece p S (VA p · 0) (VRs p · 0) (.block ((List.range 3).flatMap copySeed)) :=
  ⟨fun _ s hp h => WP.mono (wp_range_flatMap (M := isa) (N := 3) (fun j t => VRho p _ j t)
      (fun _ _ hj ht => vrho_ok hF hp hj ht) 3 (by omega_using []) s ⟨h,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩)
      fun _ ht => ⟨ht.va,ht.done⟩,
    vrel_of (Q := VTwo p S) (taintRel [.x26] (fun _ _ h => VTwo.x26 h)
      (show (taint.check (Taint.ofRegs [.x26]) (.block ((List.range 3).flatMap copySeed)) (.block [])).isSome = true
        from by with_unfolding_all rfl))
      fun _ _ _ _ hp hp' hq h h' => vc_two hF hp hp' hq h.vz.vc h'.vz.vc⟩

theorem vslots_ok {p : Params} (hF : VFacts p) {S : Nat} {σ : State} (hp : vPre p S σ)
    {e : Nat} (he : e < p.k*p.ℓ) {s : State} (h : VRs p σ e s) :
    WP isa (setIdx3 p.ℓ e) s (VS p σ e 3) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := scr_eq p
  have L := h.va.vz.vc.lay hF hp
  have hl' : p.ℓ ∈ [4,5,7] ∧ p.k*p.ℓ ≤ 56 := by vlayd
  refine WP.mono (setIdx3_ok L (by vlayd) p.ℓ e) fun t ⟨hP,hk2,hb⟩ => ?_
  have hr : VRs p σ e t := h.keep hF hp hP (.inr (by vachk hF)) (fun k hk => by vlayd) (hk2.get .x24)
  refine ⟨hr,fun k hk => ?_⟩
  have b := hb k hk
  rw [idxBytes_ok p.ℓ hl'.1 e (Nat.lt_of_lt_of_le he hl'.2) k hk,← sc_pa hP] at b
  rw [bytes34,hr.pre k hk,sc_add,seedOf,Proof.MlDsa.Verify.aSeed,integerToBytes_one,
    integerToBytes_one,List.append_assoc]
  exact congrArg (_ ++ ·) b

theorem vslots_piece {p : Params} (hF : VFacts p) {S e : Nat} (he : e < p.k*p.ℓ) :
    VPiece p S (VRs p · e) (VS p · e 3) (setIdx3 p.ℓ e) :=
  ⟨fun _ _ hp h => vslots_ok hF hp he h,
    vrel_of (Q := VTwo p S) (taintRel [.x26] (fun _ _ h => VTwo.x26 h) (slots_taint p.ℓ e))
      fun _ _ _ _ hp hp' hq h h' => vc_two hF hp hp' hq h.va.vz.vc h'.va.vz.vc⟩

theorem vseed3_eq {p : Params} {σ : State} {e : Nat} {s : State} (h : VS p σ e 3 s) {k : Nat} (hk : k < 3) :
    seed4 s.mem (pa s (sc oSA4)) k = seedOf p σ (e+k) := by
  unfold seed4
  rw [show pa s (sc oSA4)+BitVec.ofNat 64 (34*k) = pa s (sc (oSA4+34*k)) from sc_add _ _ _]
  exact h.done k hk

theorem VS.seeds {p : Params} {σ : State} {e : Nat} {s : State} (h : VS p σ e 3 s) :
    bytesAt s.mem (pa s (sc oSA4)) 102 = seedOf p σ (e+0) ++ seedOf p σ (e+1) ++ seedOf p σ (e+2) := by
  have b : ∀ k < 3,bytesAt s.mem (pa s (sc oSA4)+BitVec.ofNat 64 (34*k)) 34 = seedOf p σ (e+k) :=
    fun k hk => vseed3_eq h hk
  have b0 := b 0 (by decide)
  rw [show 34*0=0 from rfl,VG.Proof.MlKem.AArch64.ptr_zero] at b0
  rw [bytes102,b0,b 1 (by decide),b 2 (by decide)]

theorem vcall3_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {σ : State} (hp : vPre p S σ) {g : Nat} (hg : 3*g+3 ≤ p.k*p.ℓ) {s : State} (h : VS p σ (3*g) 3 s) :
    WP isa (.seq (rej3At P (sc (oRV p)) (sc oSA4) (aP (3*g)))
      (.seq (.block and24) (mask3 (aP (3*g))))) s (VRs p σ (3*g+3)) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := scr_eq p
  have L := h.va.vz.vc.lay hF hp
  refine WP.seq (WP.mono (rej3At_ok hP.s64 hP.rej3 L
    (seed := sc oSA4) (a := aP (3*g)) (ss := sc (oRV p)) (by unfold rej3Chk; vlayd))
    fun s2 ⟨hP2,h24,hred,hout⟩ => ?_)
  have L2 := L.post hP2
  have hr01 : (s2.gpr .x0).setWidth 32 = 0 ∨ (s2.gpr .x0).setWidth 32 = 1 := by
    rcases hout with ⟨h1,_⟩ | ⟨h0,_⟩; exacts [.inr h1,.inl h0]
  refine WP.seq (WP.mono (and24_ok s2) fun s20 ⟨h20,e24⟩ => ?_)
  have hP20 : PPostB S s2 s20 [] := postB_of_keep h20.keep (by decide) (by rw [h20.mem]; exact Frame.refl _ _)
  have L20 := L2.post hP20
  have hr20 : (s20.gpr .x0).setWidth 32 = 0 ∨ (s20.gpr .x0).setWidth 32 = 1 := by rw [h20.get .x0]; exact hr01
  refine WP.mono (mask3_ok L20 (a := aP (3*g)) (by vlayd) (by vlayd) hr20) fun s3 ⟨hP3,k3,hco⟩ => ?_
  have hP23 := PPostB.app hP20 hP3 (sc_bases _ (by simp))
  have hP13 := PPostB.app hP2 hP23 (sc_bases _ (by simp))
  have e2 : pa s2 (aP (3*g)) = pa s (aP (3*g)) := sc_pa hP2 _
  have e20 : pa s20 (aP (3*g)) = pa s2 (aP (3*g)) := sc_pa hP20 _
  rw [h20.get .x0,e20,e2,h20.mem] at hco
  have hco3 : ∀ k < 3,∀ i < 256,coeffAt s3.mem (poly4 (pa s (aP (3*g))) k) i =
      if (s2.gpr .x0).setWidth 32 = 1 then coeffAt s2.mem (poly4 (pa s (aP (3*g))) k) i else 0 :=
    fun k hk i hi => by rw [coeffAt_poly4,coeffAt_poly4]; exact hco _ (by omega_using [hk, hi])
  have e3 : ∀ k,pa s3 (aP (3*g+k)) = poly4 (pa s (aP (3*g))) k := fun k => by rw [pa_poly4,sc_pa hP13]
  obtain ⟨q,hq,h1,h0⟩ := h.va.ok
  have hA : ∀ e' < 3*g,polyAt s3.mem (pa s3 (aP e')) = polyAt s.mem (pa s (aP e')) := fun e' he' => L.keepPolyAt hP13 (by vlay)
  refine ⟨⟨h.va.vz.keep hF hp hP13 (by vzchk hF),h.va.nok,by rw [L.keepBytes hP13 (by vlayd)]; exact h.va.rho,
    fun e' he' => ?_,q && ((s2.gpr .x0).setWidth 32 == 1),?_,fun hq' e' he' => ?_,fun hq' => ?_⟩,
    fun k hk => by rw [L.keepBytes hP13 (by vlayd)]; exact h.vr.pre k hk⟩
  · by_cases hlt : e' < 3*g
    · exact L.keepRed hP13 (by vlay) (h.va.red e' hlt)
    · obtain ⟨k,rfl⟩ : ∃ k,e'=3*g+k := ⟨e'-3*g,by omega_using [hlt]⟩
      rw [e3]
      by_cases hret : (s2.gpr .x0).setWidth 32 = 1
      · exact (masked_one hret (hco3 k (by omega_using [he']))).2 (hred hret k (by omega_using [he']))
      · exact (masked_zero hret (hco3 k (by omega_using [he']))).1
  · rw [k3.get .x24,e24,h24,hq,and_flag _ (Q := (s2.gpr .x0).setWidth 32 = 1)
      (by rcases hr01 with h | h <;> rw [h] <;> decide)]
    exact flag_congr (by simp)
  · simp only [Bool.and_eq_true,beq_iff_eq] at hq'
    by_cases hlt : e' < 3*g
    · obtain ⟨b,hb⟩ := h1 hq'.1 e' hlt
      exact ⟨b,by rw [hb,hA e' hlt]⟩
    · obtain ⟨k,rfl⟩ : ∃ k,e'=3*g+k := ⟨e'-3*g,by omega_using [hlt]⟩
      rcases hout with ⟨_,hb⟩ | ⟨hret,_⟩
      · obtain ⟨b,hb⟩ := hb k (by omega_using [he'])
        exact ⟨b,by rw [e3,(masked_one hq'.2 (hco3 k (by omega_using [he']))).1,← vseed3_eq h (by omega_using [he'])]; exact hb⟩
      · rw [hq'.2] at hret; exact absurd hret (by decide)
  · cases hqq : q
    · obtain ⟨e',he',hn⟩ := h0 hqq; exact ⟨e',by omega_using [he'],hn⟩
    · rw [hqq] at hq'
      simp only [Bool.true_and,beq_eq_false_iff_ne,ne_eq] at hq'
      rcases hout with ⟨hret,_⟩ | ⟨_,k,hk,hn⟩
      · exact absurd hret hq'
      · exact ⟨3*g+k,by omega_using [hk],by rw [← vseed3_eq h hk]; exact hn⟩

end VG.Proof.MlDsa.AArch64.Verify

namespace VG.Proof.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params)
open VG.Spec.Sha3 (bytesAt)

theorem vcall3_piece {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {g : Nat} (hg : 3*g+3 ≤ p.k*p.ℓ) : VPiece p S (VS p · (3*g) 3) (VRs p · (3*g+3))
      (.seq (rej3At P (sc (oRV p)) (sc oSA4) (aP (3*g))) (.seq (.block and24) (mask3 (aP (3*g))))) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := scr_eq p
  refine ⟨fun _ _ hp h => vcall3_ok hP hF hp hg h,
    vrel_of (Q := fun x y => VTwo p S x y ∧ bytesAt x.mem (pa x (sc oSA4)) 102 = bytesAt y.mem (pa y (sc oSA4)) 102) ?_
      (fun _ _ _ _ hp hp' hq h h' => ⟨vc_two hF hp hp' hq h.va.vz.vc h'.va.vz.vc,by
        rw [h.seeds,h'.seeds]; simp only [seedOf,(vPub_eq hq).2.1]⟩)⟩
  have hc : rej3Chk (vR p) (vW p) (sc oSA4) (aP (3*g)) (sc (oRV p)) = true := by unfold rej3Chk; vlayd
  have ok := fun x (L : Lay S (vR p) (vW p) x) => WP.mono (rej3At_ok hP.s64 hP.rej3 L hc)
    fun _ h => (⟨_,h.1⟩ : ∃ W,PostB S x _ W)
  exact RelCT.seq (postDepQ (F := fun x x' => ∃ W,PostB S x x' W)
    (rej3At_tr hP.rej3 hP.rej3Ret (vOk p) hc (fun _ _ h => ⟨h.1.lx,h.1.ly,h.2,h.1.same⟩))
    (fun x y h => ⟨ok x h.1.lx,ok y h.1.ly⟩) fun _ _ _ _ h ⟨_,hx⟩ ⟨_,hy⟩ hr => ⟨⟨by rw [hx.sp,hy.sp]; exact h.1.x26.1,fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [hx.bs .x26 (by decide),hy.bs .x26 (by decide)]; exact h.1.x26.2 _ (List.mem_singleton_self _)⟩,hr⟩)
    (mask3_tr (by omega_using [hg, hkl]))

end VG.Proof.MlDsa.AArch64.Verify

namespace VG.Proof.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params)

theorem expA3_vpiece {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {g : Nat} (hg : 3*g+3 ≤ p.k*p.ℓ) : VPiece p S (VRs p · (3*g)) (VRs p · (3*g+3)) (expA3 P p g (r4 := oRV p)) := by
  unfold expA3
  exact VPiece.seq (vslots_piece hF (by omega_using [hg])) (vcall3_piece hP hF hg)

theorem expAll_vpiece {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p) :
    VPiece p S (VA p · 0) (VA p · (p.k*p.ℓ)) (expAll P p (r4 := oRV p)) := by
  unfold expAll
  refine (vrhos_piece hF).seq ?_
  have hB : VPiece p S (VRs p · 0) (VRs p · (3*(p.k*p.ℓ/3))) (seqR (expA3 P p (r4 := oRV p)) 0 (p.k*p.ℓ/3)) := by
    simpa only [Nat.zero_add,Nat.mul_zero] using
      (VPiece.seqR (I := fun g σ s => VRs p σ (3*g) s) (p.k*p.ℓ/3) 0 (fun g _ hg => expA3_vpiece hP hF (by omega_using [hg])))
  refine VPiece.mono (VPiece.seq (VPiece.mono hB (fun _ _ _ h => h) fun _ _ _ h => h.va)
    (VPiece.seqR (I := fun e σ s => VA p σ e s) (p.k*p.ℓ%3) (3*(p.k*p.ℓ/3))
      (fun e _ he => expA_vpiece hP hF (by omega_using [he])))) (fun _ _ _ h => h) (fun _ _ _ h => ?_)
  have he : 3*(p.k*p.ℓ/3)+p.k*p.ℓ%3 = p.k*p.ℓ := by omega_using []
  simpa only [he] using h

theorem matrix_vpiece {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p) :
    VPiece p S (fun σ s => Z0 p p.ℓ σ s ∧ normOk p σ p.ℓ) (VA p · (p.k * p.ℓ)) (matrix P p) := by
  unfold matrix
  exact (copyRho_vpiece hF).seq (expAll_vpiece hP hF)

/-- The whole triples of the matrix. -/
theorem matrix3_vpiece {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p) :
    VPiece p S (fun σ s => Z0 p p.ℓ σ s ∧ normOk p σ p.ℓ) (VA p · (3 * (p.k * p.ℓ / 3)))
      (Impl.MlDsa.AArch64.PreparedKey.Verify.matrix3 P p) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.matrix3
  have hB : VPiece p S (VRs p · 0) (VRs p · (3*(p.k*p.ℓ/3))) (seqR (expA3 P p (r4 := oRV p)) 0 (p.k*p.ℓ/3)) := by
    simpa only [Nat.zero_add,Nat.mul_zero] using
      (VPiece.seqR (I := fun g σ s => VRs p σ (3*g) s) (p.k*p.ℓ/3) 0 (fun g _ hg => expA3_vpiece hP hF (by omega_using [hg])))
  exact (copyRho_vpiece hF).seq ((vrhos_piece hF).seq (VPiece.mono hB (fun _ _ _ h => h) fun _ _ _ h => h.va))

theorem ball_vpiece {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p) :
    VPiece p S (VM p) (VB p) (ball P p) := by
  unfold ball sampled
  exact (ballCall_vpiece hP hF).seq (ballTail_vpiece hF)

end VG.Proof.MlDsa.AArch64.Verify

end

/-!
# ML-DSA verification on AArch64: `vg_mldsa44_verify`, `vg_mldsa65_verify`, `vg_mldsa87_verify`

The checks and the taint analyses of `c̃′ = H(μ ‖ w1Encode(w′₁))`
(`hash_chk`, `hash_taint`) and of its comparison with `c̃` (`cmp_taint`), and
the epilogue (`epi_vpiece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt Bounds minBounds rejNTTPoly sampleInBall simpleBitPack verifyMu normRq normR)
open VG.Proof.MlDsa (polyAt Reduced PolyIs HintIs)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Proof.MlDsa.Verify (w1Row aSeed)

/-- `verifyMu` of the inputs of a run from `σ`, with the bounds `b`. -/
abbrev vv (p : Params) (σ : State) (b : Bounds) : Option Bool := verifyMu p b (vPk p σ) (vMu σ) (vSig p σ)

/-- At the end, before the epilogue: the result in `x24`. -/
def VFin (p : Params) (σ s : State) : Prop :=
  VC p σ s ∧ ((s.gpr .x24 = 1 ∧ ∃ b, vv p σ b = some true) ∨ (s.gpr .x24 = 0 ∧ vv p σ minBounds ≠ some true))

theorem false_ne {p : Params} {σ : State} {b : Bounds} (h : vv p σ b = some false) : vv p σ minBounds ≠ some true :=
  fun hm => by
    have e₁ := Proof.MlDsa.Verify.verifyMu_mono (Proof.MlDsa.Verify.bmax_left b minBounds).rejNTT
      (Proof.MlDsa.Verify.bmax_left b minBounds).ball h
    have e₂ := Proof.MlDsa.Verify.verifyMu_mono (Proof.MlDsa.Verify.bmax_right b minBounds).rejNTT
      (Proof.MlDsa.Verify.bmax_right b minBounds).ball hm
    rw [e₁] at e₂
    cases e₂

/-! ## The hash -/

/-- `w1Encode(w′₁)`. -/
abbrev w1Enc (p : Params) (σ : State) (h : List (Vector Bool Spec.MlDsa.n)) (A' : Nat → Nat → Poly) (c0 : Poly) :
    List Byte :=
  (List.range p.k).flatMap fun r => simpleBitPack (w1Row p (vPk p σ) (vSig p σ) A' (ntt c0) h r) (w1Max p)

/-- The input pieces of the hash. -/
abbrev hIns (p : Params) : List Impl.MlKem.AArch64.Piece :=
  [⟨.x26, oMV, 64⟩, ⟨.x26, oP (p.k * p.ℓ + 0), p.k * w1Len p⟩]

theorem hash_chk {p : Params} (hF : VFacts p) : hashChk (vR p) (vW p) (hIns p) ⟨.x26, oCT, p.ctildeLen⟩ = true := by
  have := hF.k; have := hF.l; have := hF.kl; have := hF.scr; have := hF.ct.2; have := hF.w1
  unfold hashChk hashChkAt pieceChk; vlayd

theorem hash_taint {p : Params} (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    ∀ {P : State → State → Prop}, (∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ bases, x.gpr r = y.gpr r) →
      RelCT isa P ((shake256With keccak.callee) (hIns p) [⟨.x26, oCT, p.ctildeLen⟩]) fun _ _ => True := by
  intro P hr
  obtain ⟨hint, hh⟩ := keccak.mldsaVerifyHashTaint p hp
  exact VectorTaint.relRegs bases hr hh

theorem cmp_taint {p : Params} (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    ∀ {P : State → State → Prop}, (∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ bases, x.gpr r = y.gpr r) →
      RelCT isa P (cmpAnd (sc oCT) (.x27, 0) p.ctildeLen) fun _ _ => True := by
  intro P hr
  rcases hp with rfl | rfl | rfl
  · exact taintRel bases hr (by taint_decide)
  · exact taintRel bases hr (by taint_decide)
  · exact taintRel bases hr (by taint_decide)

theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-! ## The function -/

theorem normOk_zero (p : Params) (σ : State) : normOk p σ 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem epi_vpiece {S : Nat} {p : Params} (hF : VFacts p) :
    VPiece p S (VFin p) (fun σ s => abiPreserved σ s ∧ (Spec.MlDsa.verifyContract p AArch64.abi S).post σ s)
      (.block epi) := by
  refine ⟨fun σ s hp ⟨hv, hr⟩ => ?_, vrel_of (Q := VTwo p S) (taintRel [.x26] (fun x y h => h.x26)
    (by taint_decide)) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => vc_two hF p₁ p₂ pub h₁.1 h₂.1⟩
  have L := hv.lay hF hp
  have hin : InRegions (s.rd ++ s.wr) (σ.gpr .x3 + BitVec.ofNat 64 SV) 48 := by
    have := L.inR (p := svP) (l := 48) (by have := hF.scr; have := hF.k; vlayd)
    rwa [pa, hv.top.x26] at this
  refine WP.mono (epi_ok hv.top hin) fun s' ⟨ha, hx, _⟩ => ⟨ha, ?_⟩
  sig_post [Spec.MlDsa.verifyContract, Spec.MlDsa.verifySig, AArch64.abi, VG.AArch64.argRegs]
  rcases hr with ⟨e, hb⟩ | ⟨e, hb⟩
  · exact .inl ⟨by rw [hx, e]; rfl, hb⟩
  · exact .inr ⟨by rw [hx, e]; rfl, hb⟩

end VG.Proof.MlDsa.AArch64.Verify
